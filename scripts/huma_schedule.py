"""Run the unmodified kernel validator with long replays at the front."""
from pathlib import Path
import re

_REPLAY = re.compile(rb"^validation/(\w+)\.log checked \d+ libraries in ([0-9]+(?:\.[0-9]+)?)s$")
_COMPILE = re.compile(rb'^0 0 vo_compile_time "([0-9]+(?:\.[0-9]+)?)"$', re.M)


def replay_times(folder):
    """Use the most recent measured replay, ignoring cache hits and partial lines."""
    records = {}
    try:
        logs = list(folder.glob("*.log"))
    except OSError:
        return records
    for log in logs:
        try:
            if log.is_symlink() or not log.is_file():
                continue
            stamp = (log.stat().st_mtime_ns, log.name)
            with log.open("rb") as stream:
                for line in stream:
                    hit = _REPLAY.match(line)
                    if hit:
                        name = hit[1].decode("ascii")
                        if name not in records or records[name][0] <= stamp:
                            records[name] = (stamp, float(hit[2]))
        except OSError:
            continue
    return {name: item[1] for name, item in records.items()}


def compile_time(vo):
    """Fallback for new modules and builds without saved replay logs."""
    path = Path(vo)
    try:
        aux = path.with_name("." + path.stem + ".aux")
        with aux.open("rb") as stream:
            stream.seek(max(0, aux.stat().st_size - 4096))
            match = _COMPILE.search(stream.read())
            return float(match[1]) if match else 0.0
    except OSError:
        return 0.0


def ordered(groups, history):
    def estimate(name):
        if name in history:
            return history[name]
        return sum(compile_time(target) for target in groups[name])

    return sorted(groups, key=estimate, reverse=True)


def prioritize(names, groups, directory):
    """Start likely cache misses early. Only influence ordering, never evidence."""
    def changed(name):
        try:
            stamp = (directory / (name + ".json")).stat().st_mtime_ns
            return any(Path(target).stat().st_mtime_ns >= stamp for target in groups[name])
        except OSError:
            return True
    return sorted(names, key=changed, reverse=True)


def run(validator):
    # Reorder only. Validation commands, content hashes, evidence, checks,
    # error propagation and worker count all remain owned by huma_validate.
    names = ordered(validator.groups, replay_times(Path.cwd().parent))
    names = prioritize(names, validator.groups, Path("validation"))
    validator.groups = {name: validator.groups[name] for name in names}
    return validator.main()


if __name__ == "__main__":
    import huma_validate
    run(huma_validate)
