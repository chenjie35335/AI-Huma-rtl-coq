"""Exercise incremental kernel replay and atomic publication on a tiny project."""
import fcntl
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
BASE = [sys.executable, str(ROOT / "huma_schedule.py")]
STAGE = [sys.executable, str(ROOT / "huma_stage.py")]


def run(command=STAGE, *, expect=0):
    result = subprocess.run(command, capture_output=True, text=True)
    assert result.returncode == expect, (result.returncode, result.stdout, result.stderr)
    assert ("Kernel replay complete for" in result.stdout) == (expect == 0)
    return result.stdout


def state():
    directory = Path("validation")
    assert not directory.is_symlink()
    result = {}
    for path in directory.iterdir():
        assert path.is_file() and not path.is_symlink()
        info = path.stat()
        digest = hashlib.sha256(path.read_bytes()).digest()
        result[path.name] = (info.st_ino, info.st_mtime_ns, digest)
    return result


def check():
    Path("proof").mkdir()
    src = ["proof/HumaDutNative.v", "proof/HumaDutUnique.v", "proof/HumaAux.v"]
    Path("_CoqProject.full").write_text("-Q proof Huma\n" + "\n".join(src) + "\n")
    Path(".Makefile.full.d").touch()
    for path in src:
        Path(path).write_text("Lemma check: True. Proof. exact I. Qed.\n")
        subprocess.run(["rocq", "compile", "-Q", "proof", "Huma", path], check=True)

    assert run().count(" checked ") == 3
    assert run(BASE).count("reused") == 3
    original = state()
    assert run().count("reused") == 3 and state() == original
    print("OK cold, stock cache compatibility and exact warm inode equality")

    with Path(".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        run(expect=1)
        assert state() == original
    inherited = ["bash", "-c", 'exec 9>.lock; flock 9; exec "$@"', "sh", *STAGE]
    assert run(inherited).count("reused") == 3
    print("OK concurrent lock rejection and inherited lock")

    Path("validation/HumaDutUnique.log").write_text("corrupted")
    old = state()
    # Keep even the interrupted process's temporary output inside the fixture.
    setup = f"""
import os, sys
sys.path.insert(0, {str(ROOT)!r})
import huma_stage as stage, huma_validate as validator, huma_schedule as schedule
tempdir = stage.tempfile.TemporaryDirectory
stage.tempfile.TemporaryDirectory = lambda **kw: tempdir(**dict(kw, dir="."))
"""
    for inject, status in [
        ("stage.exchange = lambda a, b: os._exit(13)", 13),
        ("validator.subprocess.call = lambda *a, **k: 1", 1),
    ]:
        code = setup + inject + "\nstage.replay(validator, schedule)"
        run([sys.executable, "-c", code], expect=status)
        assert state() == old
    print("OK interrupted exchange and failed kernel leave previous generation")

    assert run().count("reused") == 2
    new = state()
    assert {name for name in old if old[name] != new[name]} == {"HumaDutUnique.log"}
    print("OK single tampered log rechecked, only changed output replaced")
    with Path(src[1]).open("a") as source:
        source.write("(* revised *)\n")
    assert run().count("reused") == 2
    assert run(BASE).count("reused") == 3
    print("OK source invalidation and stock reuse")


if __name__ == "__main__":
    os.environ.update(HUMA_INCREMENTAL="1", JOBS="2")
    original_path = Path.cwd()
    with tempfile.TemporaryDirectory() as fixture:
        try:
            os.chdir(fixture)
            check()
        finally:
            os.chdir(original_path)
