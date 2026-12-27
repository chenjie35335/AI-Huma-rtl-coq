"""Parallel kernel replay for the isolated Rocq 9.0.1 full build."""
import concurrent.futures
import hashlib
import json
from functools import lru_cache
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import time
from threading import Lock

flags, modules = [], set()
for line in Path("_CoqProject.full").read_text().splitlines():
    if line.startswith(("-R ", "-Q ")):
        flags.extend(shlex.split(line))
    elif line.endswith(".v"):
        modules.add(line + "o")

# Rocq 9.0.1's checker cannot deserialize PrimString VM bytecode. Keep the
# native RTLIL proofs in ordinary kernel mode. Enable bytecode on checker
# declaration computations, where pure reduction takes much longer.
pages = sorted(m for m in modules if m.startswith("proof/HumaDutPages"))
# Check expensive proofs separately. Propagate the split to dependants
# so the same expensive reductions are not repeated in a recursive job.
directs = {m for m in modules if m.startswith(("proof/HumaRef", "proof/HumaDutUnique",
                                               "proof/HumaDutDecl", "proof/HumaDutAudit",
                                               "proof/HumaDutGuard", "proof/HumaDutInput",
                                               "proof/HumaDutSlots",
                                               "proof/HumaEmbed"))}
deps = {}
for line in Path(".Makefile.full.d").read_text().splitlines():
    targets, _, inputs = line.partition(":")
    if targets.startswith("proof/") and targets.split()[0] in modules:
        deps[targets.split()[0]] = set(inputs.split()) & modules
while True:
    extra = {m for m, ds in deps.items() if ds & directs} - directs
    if not extra:
        break
    directs.update(extra)
native = {m for m in modules if m.startswith(("proof/HumaDut", "proof/HumaNative",
                                               "verification/dut/Huma"))}
native.update(m for m in modules if m.startswith("proof/HumaEmbed"))
groups = {}
for m in sorted(directs & native):
    groups[Path(m).stem] = [m]
groups["checker"] = sorted(modules - native - directs)
groups["native"] = sorted(native - set(pages) - directs)
for m in pages + sorted(directs - native):
    groups[Path(m).stem] = [m]

logdir = Path("validation")
logdir.mkdir(exist_ok=True)
checker = shutil.which("rocqchk")
if not checker:
    raise SystemExit("rocqchk unavailable")


def digest(filename):
    with open(filename, "rb") as stream:
        return hashlib.sha256(stream.read()).hexdigest()


def command(name):
    targets = groups[name]
    direct = targets[0] in directs
    args = [checker, "-o", *flags]
    if targets[0] not in native:
        args += ["-bytecode-compiler", "yes"]
    if direct:
        args.append("-norec")
    return args + targets


# Many groups share the same transitive imports. Resolve each spelling
# once per run and recheck all paths at the end, including symlinks.
cwd = Path.cwd()
resolved = {}
resolve_lock = Lock()


def intern_path(filename):
    if filename not in resolved:
        with resolve_lock:
            if filename not in resolved:
                resolved[filename] = Path(filename).resolve(strict=True)
    return resolved[filename]


def parse_log(name):
    targets = groups[name]
    direct = targets[0] in directs
    log = logdir / (name + ".log")
    loaded, verified = set(), set()
    success = False
    with log.open() as stream:
        for line in stream:
            if line.startswith("[intern "):
                loaded.add(intern_path(line[8:].rstrip().removesuffix(" ...")))
            elif line.startswith("Checking library: "):
                verified.add(line.split()[-1])
            elif line.startswith("Modules were successfully checked"):
                success = True
    required = {Path(m).resolve() for m in targets}
    # Only the requested library is checked in a -norec invocation. All
    # dependencies must be checked in the same build by another invocation.
    checked = required if direct else loaded
    if (not success or not required <= loaded or len(verified) != len(checked)
            or (direct and verified != {"Huma." + name})):
        raise RuntimeError(f"Kernel replay failed or incomplete, see {log}")
    return loaded, checked


# The closure is taken from actual rocqchk imports, including libraries
# outside the project. Include sources, Load fragments, tools and options.
# Avoid parallel first misses for large common inputs. Cache lifetime is
# one invocation. Each digest is independently recomputed after replay.
hashes_seen = {}
hash_lock = Lock()


def fingerprint(path):
    if path not in hashes_seen:
        with hash_lock:
            if path not in hashes_seen:
                hashes_seen[path] = digest(path)
    return hashes_seen[path]


@lru_cache(maxsize=None)
def inputs_for(path):
    if not path.is_relative_to(cwd):
        return (path,), None
    source = path.with_suffix(".v")
    fragment = None
    if source.parent == cwd / "verification/checker":
        fragment = source.with_name(source.stem.split("_")[0] + "_Notation.v")
    return (path, source), fragment


def cache_record(name, loaded):
    files = {Path(checker), Path(shutil.which("rocq")), Path(__file__)}
    for path in loaded:
        inputs, fragment = inputs_for(path)
        files.update(inputs)
        if fragment is not None and fragment.exists():
            files.add(fragment)
    hashes = {str(p): fingerprint(p) for p in sorted(files, key=lambda p: p.parts)}
    log = logdir / (name + ".log")
    hashes[str(log)] = digest(log)
    return {"argv": command(name), "hashes": hashes}


def check(name):
    log = logdir / (name + ".log")
    record = logdir / (name + ".json")
    start = time.monotonic()
    if os.getenv("HUMA_INCREMENTAL") == "1" and record.exists() and log.exists():
        try:
            loaded, checked = parse_log(name)
            if json.loads(record.read_text()) == cache_record(name, loaded):
                print(f"{log} reused {len(checked)} checked libraries", flush=True)
                return loaded, checked
        except (OSError, ValueError, RuntimeError):
            pass  # Missing or invalid evidence requires a fresh kernel run.
    with log.open("w") as out:
        rc = subprocess.call(command(name), stdout=out, stderr=subprocess.STDOUT)
    if rc:
        raise RuntimeError(f"Kernel replay failed, see {log}")
    loaded, checked = parse_log(name)
    print(f"{log} checked {len(checked)} libraries in {time.monotonic()-start:.2f}s", flush=True)
    return loaded, checked


def main():
    snapshot = {p: digest(p) for p in sorted(modules | {checker})}
    needed = {Path(m).resolve() for m in modules}
    covered = set()
    results = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=int(os.getenv("JOBS", "24"))) as pool:
        for name, (loaded, checked) in zip(groups, pool.map(check, groups)):
            needed.update(loaded)
            covered.update(checked)
            results[name] = loaded
    if needed - covered:
        raise SystemExit(f"Unchecked dependencies {sorted(needed - covered)}")
    for p, expected in snapshot.items():
        if digest(p) != expected:
            raise SystemExit(f"Changed during validation {p}")
    records = {name: cache_record(name, loaded) for name, loaded in results.items()}
    for p, expected in {p: h for record in records.values() for p, h in record["hashes"].items()}.items():
        if digest(p) != expected:
            raise SystemExit(f"Dependency changed during validation {p}")
    for filename, path in resolved.items():
        if Path(filename).resolve(strict=True) != path:
            raise SystemExit(f"Import path changed during validation {filename}")
    for name, data in records.items():
        (logdir / (name + ".json")).write_text(json.dumps(data, indent=2) + "\n")
    (logdir / "artifacts.sha256").write_text("".join(f"{h}  {p}\n" for p, h in snapshot.items()))
    print(f"Kernel replay complete for {len(modules)} project modules and {len(needed)} libraries in total")


if __name__ == "__main__":
    main()
