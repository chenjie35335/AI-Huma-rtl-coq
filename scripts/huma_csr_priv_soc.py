"""Check CSR privilege at the first retirement after MRET, including earlier errors."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1])
ports = [i for i, line in enumerate(Path("verification/reference/CheckerWithAction.sv")
         .read_text().splitlines(), 1) if line.startswith("      assert(")]
assert len(ports) == 71
addresses = [0x305, 0x341, 0x342, 0x304, 0x344, 0x343, 0x340, 0x300, 0x303, 0x302,
             0x141, 0x105, 0x142, 0x140, 0x143, 0x100, 0x104, 0x144, 0x180, 0xf14, 0x301]
fault = [24, 25, 27, 33, 40, 49, 67]


def test(row):
    name, rom, tick, expected, trap = row
    args = [f"+i{i}={word:08x}" for i, word in enumerate(rom)]
    log = subprocess.run([str(root/"obj/VIdleSoc"), "+verilator+error+limit+100", *args],
                         text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         timeout=90, check=True).stdout
    (root/f"{name}.log").write_text(log)
    errors = [(int(t), ports.index(int(n))) for t, n in
              re.findall(r"\[(\d+)\] %Error: CheckerWithAction.sv:(\d+):", log)
              if int(t) <= tick*10+5]
    assert errors == [(tick*10+5, p) for p in expected], (name, errors)
    assert sum(int(t) <= tick*10+5 for t in re.findall(r"\[(\d+)\] %Error:", log)) == len(errors)
    npc = 0 if trap else 4
    ref = 0 if expected else 4
    assert f"cycle={tick} pc=00000000 insn={rom[0]:08x} excp={trap} irq=0 NPC={npc:08x}/{ref:08x}" in log
    if tick > 28:
        assert f"cycle={tick-27} pc={4*(len(rom)-1):08x} insn=30200073 excp=0 irq=0 NPC=00000000/00000000" in log
    print(name, errors)


cases = []
for a in addresses:
    read = (a << 20) | 0x20f3
    cases.append((f"priv_u_{a:03x}", [read, 0x30200073], 82, fault, 0))
    cases.append((f"priv_s_{a:03x}", [read, 0x1137, 0x115113, 0x30011073, 0x30200073],
                  145, fault if (a >> 8) & 3 > 1 else [], 0))
cases.extend([
    ("satp_tvm", [0x180020f3, 0x101137, 0x80010113, 0x30011073, 0x30200073], 145, fault, 0),
    ("mhartid_write", [0xf1409073], 28, [24, 25, 33, 40, 49], 0),
    ("unknown_csr", [0x399020f3], 28, [41], 1),
    ("debug_csr", [0x7b0020f3], 28, [41], 1)])
with ThreadPoolExecutor(5) as pool:
    list(pool.map(test, cases))
