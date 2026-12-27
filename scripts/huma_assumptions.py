"""Audit the aggregate theorem on the exact compiled full-build snapshot."""
import hashlib
import json
import os
import re
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import time

top = Path("proof/HumaDutProofScope.vo")
out = Path("audit")
out.mkdir(exist_ok=True)
source = out / "HumaAssumptions.v"
source.write_text("From Huma Require HumaDutProofScope.\n"
                  "Print Assumptions HumaDutProofScope.ProofScope.execution.\n")
log = out / "prefix.log"
record = out / "prefix.json"
rocq = shutil.which("rocq")
args = [rocq, "compile", "-q", "-time"]
for line in Path("_CoqProject.full").read_text().splitlines():
    if line.startswith(("-R ", "-Q ")):
        args.extend(shlex.split(line))
args.append(str(source))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def snapshot():
    # Traverse the same local Require/Load graph as make. Missing dependency
    # information or missing .vo files must fail even on a cache hit.
    graph = {}
    path_cache = {}
    def graph_path(name):
        if name not in path_cache:
            path_cache[name] = Path(name)
        return path_cache[name]
    for line in Path(".Makefile.full.d").read_text().splitlines():
        lhs, _, rhs = line.partition(":")
        names = lhs.split()
        if names and names[0].endswith(".vo"):
            graph[graph_path(names[0])] = {graph_path(p) for p in rhs.split() if p.endswith((".vo", ".v"))}
    files = {source, Path(__file__), Path(rocq)}
    pending = [top]
    while pending:
        path = pending.pop()
        if path in files:
            continue
        files.add(path)
        files.add(path.with_suffix(".v"))
        for item in graph[path]:
            if item.suffix == ".vo":
                pending.append(item)
            else:
                files.add(item)
    # Include toolchain modules that rocq dep treats as preinstalled.
    config = subprocess.check_output([rocq, "compile", "-config"], text=True)
    paths = dict(line.split("=", 1) for line in config.splitlines() if "=" in line)
    files.add(Path(paths["COQCORELIB"]) / "rocqworker")
    files.update(Path(paths["COQLIB"]).rglob("*.vo"))
    return {"command": args, "hashes": {str(f): digest(f) for f in sorted(files)}}


# Exact Rocq 9.0.1 report for this aggregate. Any change, even a missing
# primitive, requires an explicit review of the theorem and its dependencies.
PRIMITIVES = frozenset({
    "PrimInt63.add : PrimInt63.int -> PrimInt63.int -> PrimInt63.int",
    "PrimInt63.eqb : PrimInt63.int -> PrimInt63.int -> bool",
    "PrimInt63.int : Set",
    "PrimInt63.land : PrimInt63.int -> PrimInt63.int -> PrimInt63.int",
    "PrimInt63.lsr : PrimInt63.int -> PrimInt63.int -> PrimInt63.int",
    "PrimInt63.ltb : PrimInt63.int -> PrimInt63.int -> bool",
    "PrimInt63.sub : PrimInt63.int -> PrimInt63.int -> PrimInt63.int",
    "PrimString.get : PrimString.string -> PrimInt63.int -> PrimString.char63",
    "PrimString.length : PrimString.string -> PrimInt63.int",
    "PrimString.string : Set",
})


def check_report(output):
    # -time prints exactly one timing line for each of the two commands.
    # Match the complete lines so that only timing data can vary.
    number = r"[0-9]+(?:\.[0-9]*)?"
    timing = rf" {number} secs \({number}u,{number}s\)"
    first = "Chars 0 - 36 [From~Huma~Require~HumaDutProof...]"
    last = "Chars 37 - 94 [Print~Assumptions~HumaDutProof...]"
    lines = output.split("\n")
    if (len(lines) < 4 or lines[1] != "Axioms:" or lines[-1] != ""
            or not re.fullmatch(re.escape(first) + timing, lines[0])
            or not re.fullmatch(re.escape(last) + timing, lines[-2])):
        sys.exit("Incomplete or malformed Print Assumptions report for ProofScope.execution")
    body = lines[2:-2]
    actual = set(body)
    if len(body) != len(actual):
        sys.exit("Duplicate assumption in ProofScope.execution")
    if actual != PRIMITIVES:
        sys.exit(f"Unexpected assumptions for ProofScope.execution. "
                 f"Missing {sorted(PRIMITIVES - actual)}, unexpected {sorted(actual - PRIMITIVES)}")


start = time.monotonic()
before = snapshot()
# Custom external load paths are not described by the local make graph.
cacheable = not any(os.getenv(k) for k in ("COQPATH", "ROCQPATH"))
if cacheable and os.getenv("HUMA_INCREMENTAL") == "1" and record.exists() and log.exists():
    try:
        cached = log.read_bytes()
        expected = dict(before, log=hashlib.sha256(cached).hexdigest())
        if json.loads(record.read_text()) == expected and snapshot() == before:
            output = cached.decode("utf-8")
            check_report(output)
            print("Reused Print Assumptions for ProofScope.execution", flush=True)
            print(output, end="")
            sys.exit(0)
    except (ValueError, OSError):
        pass

print("Checking Print Assumptions for ProofScope.execution", flush=True)
result = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
log.write_text(result.stdout)
print(result.stdout, end="")
if result.returncode:
    sys.exit(result.returncode)
check_report(result.stdout)
if snapshot() != before:
    sys.exit("Inputs changed during Print Assumptions")
if cacheable:
    report_hash = hashlib.sha256(result.stdout.encode("utf-8")).hexdigest()
    record.write_text(json.dumps(dict(before, log=report_hash), indent=2) + "\n")
print(f"ProofScope.execution assumptions checked in {time.monotonic()-start:.2f}s")
