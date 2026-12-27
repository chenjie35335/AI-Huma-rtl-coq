"""Retire loads and stores at all four byte offsets of a mapped DDR word."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1])
ports = [i for i, line in enumerate(Path("verification/reference/CheckerWithAction.sv")
         .read_text().splitlines(), 1) if line.startswith("      assert(")]
assert len(ports) == 71


def check(row):
    store, f, off = row
    size = 1 << (f & 3)
    op = (0x00208023 | off << 7) if store else (0x8103 | off << 20)
    insn = op | f << 12
    name = f"alignment_{insn:08x}"
    data = subprocess.run([str(root/"obj/VIdleSoc"), "+verilator+error+limit+100",
                           "+i0=800000b7", f"+i1={insn:08x}"], check=True,
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=90).stdout
    (root / f"{name}.log").write_text(data)
    match = re.search(rf"cycle=(\d+) pc=00000004 insn={insn:08x} excp=0 irq=0 NPC=(\S+)", data)
    expected = []
    if off % size:
        expected = [18 if store else 17, 24, 25, 33, 39, 40, 41, 49]
        if not store:
            expected.append(67)
    assert match and match[2] == ("00000008/00000000" if expected else "00000008/00000008"), name
    until = int(match[1])*10+5
    actual = [(int(t), ports.index(int(n))) for t, n in
              re.findall(r"\[(\d+)\] %Error: CheckerWithAction.sv:(\d+):", data) if int(t) <= until]
    print(name, size, off, actual)
    assert actual == [(until, p) for p in expected], (name, actual)
    assert sum(int(t) <= until for t in re.findall(r"\[(\d+)\] %Error:", data)) == len(actual)


with ThreadPoolExecutor(5) as pool:
    list(pool.map(check, [(store, f, off) for store in (False, True)
                          for f in ((0, 1, 2) if store else (0, 1, 2, 4, 5))
                          for off in range(4)]))
