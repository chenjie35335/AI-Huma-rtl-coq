"""Check the first retirement of reserved RV32 subencodings and valid neighbors."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import re
import subprocess
import sys

root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("build/huma-idle-soc")
lines = Path("verification/reference/CheckerWithAction.sv").read_text().splitlines()
indices = [n for n, line in enumerate(lines, 1) if line.startswith("      assert(")]
assert len(indices) == 71


def cases():
    exc = [25, 33, 40, 49]
    yield 0x100020af, [24] + exc + [67]  # LR.W outside RV32IM
    integer = [24] + exc + [67]
    for f in range(8):
        yield 0x040000b3 | f << 12, integer
        if f not in (0, 5):
            yield 0x400000b3 | f << 12, integer
    for top in (1, 32, 33):
        for f in (1, 5):
            if (top, f) != (32, 5):
                yield top << 25 | f << 12 | 0x93, integer
    # The chosen branch and JALR encodings redirect to PC 0 and can repeat.
    for base, fields, expected in [
            (0xe7, range(1, 8), exc + [67]), (0x63, [2, 3], exc),
            (0x0f, range(2, 8), [24] + exc),
            (0x83, [3, 6, 7], [17, 24] + exc + [67]),
            (0x23, range(3, 8), [18, 24] + exc)]:
        for f in fields:
            yield base | f << 12, expected
    for word in [0x00200073, 0x00004073]:
        yield word, [24] + exc
    for word in [0x93, 0x4093, 0x1013, 0x40005093, 0x400000b3, 0x400050b3,
                 0x020000b3, 0x020040b3, 0x17, 0x37]:
        yield word, []


def run(case):
    word, expected = case
    args = [str(root / "obj/VIdleSoc"), "+verilator+error+limit+100", "+rise=90", f"+i0={word:08x}"]
    log = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                         timeout=90, check=True).stdout
    path = root / f"encoding_{word:08x}.log"
    path.write_text(log)
    first = re.search(r"cycle=(\d+) pc=(\w+) insn=(\w+) excp=(.) irq=(.)", log)
    if not first or first.groups()[1:] != ("00000000", f"{word:08x}", "0", "0"):
        raise RuntimeError(f"unexpected first retirement, see {path}")
    stop = 10 * int(first[1]) + 5
    errors = [(int(t), indices.index(int(n))) for t, n in
              re.findall(r"\[(\d+)\] %Error: .*?CheckerWithAction\.sv:(\d+):", log) if int(t) <= stop]
    total = sum(int(t) <= stop for t in re.findall(r"\[(\d+)\] %Error:", log))
    if total != len(expected) or errors != [(stop, n) for n in expected]:
        raise RuntimeError(f"unexpected first errors {errors}, see {path}")
    return f"{word:08x} first={first[1]} errors={expected}"


with ThreadPoolExecutor(max_workers=int(os.getenv("SIM_JOBS", "4"))) as pool:
    for result in pool.map(run, cases()):
        print(result, flush=True)
