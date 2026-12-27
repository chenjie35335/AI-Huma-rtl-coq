"""Run huma_schedule on a private copy, then atomically publish its evidence."""
import contextlib
import ctypes
import fcntl
import os
from pathlib import Path
import shutil
import stat
import sys
import tempfile


@contextlib.contextmanager
def exclusive():
    """Reuse huma_prove.sh's flock on FD 9 or lock independently."""
    lock = Path(".lock")
    try:
        inherited = os.path.samestat(os.fstat(9), lock.stat())
    except OSError:
        inherited = False
    if inherited:
        fcntl.flock(9, fcntl.LOCK_EX | fcntl.LOCK_NB)
        yield
    else:
        with lock.open("a") as stream:
            fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
            yield


class Output:
    """Preserve the validator's relative labels while redirecting all disk I/O."""
    def __init__(self, root, label=Path("validation")):
        self.root = root
        self.label = label

    def __truediv__(self, name):
        if Path(name).name != name or name in ("", ".", ".."):
            raise ValueError(f"Invalid validation output {name!r}")
        return Output(self.root, self.label / name)

    def __str__(self):
        return str(self.label)

    def __fspath__(self):
        return os.fspath(self.root / self.label)

    def open(self, *args, **kwargs):
        return Path(os.fspath(self)).open(*args, **kwargs)

    def exists(self):
        return Path(os.fspath(self)).exists()

    def read_text(self):
        return Path(os.fspath(self)).read_text()

    def write_text(self, content):
        return Path(os.fspath(self)).write_text(content)


def inventory(folder):
    if not stat.S_ISDIR(folder.lstat().st_mode):
        raise ValueError(f"Not a plain directory: {folder}")
    files = set()
    for entry in os.scandir(folder):
        if not entry.is_file(follow_symlinks=False):
            raise ValueError(f"Not a regular file: {entry.path}")
        files.add(entry.name)
    return files


def exchange(a, b):
    # Linux renameat2(AT_FDCWD, a, AT_FDCWD, b, RENAME_EXCHANGE).
    rename = ctypes.CDLL(None, use_errno=True).renameat2
    if rename(-100, os.fsencode(a), -100, os.fsencode(b), 2) != 0:
        err = ctypes.get_errno()
        raise OSError(err, os.strerror(err))


def publish(live, staged, original):
    names = inventory(staged)
    if not original <= names or "artifacts.sha256" not in names:
        raise RuntimeError("Incomplete replay output")
    changed = {n for n in names if n not in original or
               (staged/n).read_bytes() != (live/n).read_bytes()}
    if not changed:
        return
    # Both sides of the exchange are real directories on the persistent disk.
    # Even SIGKILL cannot leave validation pointing to a temporary path.
    with tempfile.TemporaryDirectory(prefix=".publish-", dir=live.parent) as tmp:
        candidate = Path(tmp)
        for n in names - changed:
            os.link(live/n, candidate/n)
        for n in changed:
            shutil.copyfile(staged/n, candidate/n)
            if (candidate/n).read_bytes() != (staged/n).read_bytes():
                raise RuntimeError(f"Copy failed for {n}")
        candidate.chmod(stat.S_IMODE(live.stat().st_mode))
        exchange(live, candidate)


class Status:
    """Hold the completion message until the persistent copy is ready."""
    def __init__(self, stream):
        self.stream = stream
        self.done = ""

    def write(self, text):
        if self.done or text.startswith("Kernel replay complete for "):
            self.done += text
            return len(text)
        return self.stream.write(text)

    def flush(self):
        self.stream.flush()


def replay(validator, schedule):
    live = validator.logdir
    if live != Path("validation"):
        raise RuntimeError("Unexpected validation layout")
    original = inventory(live)
    status = Status(sys.stdout)
    with tempfile.TemporaryDirectory(dir="/tmp", prefix="huma-check-") as tmp:
        staged = Path(tmp) / live
        staged.mkdir()
        for name in original:
            shutil.copyfile(live/name, staged/name)
        # The final pass reopens the recorded log names as plain strings.
        # Redirect just these reads, keeping every digest and comparison intact.
        def staged_open(file, *args, **kwargs):
            if isinstance(file, str) and Path(file).parent == live:
                file = Path(tmp) / file
            return open(file, *args, **kwargs)

        if "open" in vars(validator):
            raise RuntimeError("Unexpected validator I/O setup")
        validator.logdir = Output(Path(tmp))
        validator.open = staged_open
        try:
            with contextlib.redirect_stdout(status):
                schedule.run(validator)
        finally:
            validator.logdir = live
            del validator.open
        if not status.done:
            raise RuntimeError("Missing replay completion")
        publish(live, staged, original)
    print(status.done, end="", flush=True)


if __name__ == "__main__":
    with exclusive():
        import huma_schedule
        import huma_validate
        replay(huma_validate, huma_schedule)
