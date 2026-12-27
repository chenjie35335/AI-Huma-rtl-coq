"""Compare the first interrupt edge independently of later handler fetches."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1])
source = Path("verification/reference/CheckerWithAction.sv").read_text().splitlines()
ports = [i for i, line in enumerate(source, 1) if line.startswith("      assert(")]
assert len(ports) == 71


def check(case):
    name, args, cycle, npc, mip, expected = case
    log = subprocess.run([str(root/"obj/VIdleSoc"), "+verilator+error+limit+100", *args],
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                         check=True, timeout=90).stdout
    (root / f"{name}.log").write_text(log)
    edge = re.search(r"cycle=(\d+) pc=\w+ insn=\w+ excp=1 irq=1 NPC=(\S+) .*?MIP=(\S+)", log)
    errors = [(int(t), ports.index(int(n))) for t, n in
              re.findall(r"\[(\d+)\] %Error: CheckerWithAction.sv:(\d+):", log)
              if int(t) <= cycle*10+5]
    assert edge and edge.groups() == (str(cycle), npc, mip), (name, edge)
    assert errors == expected, (name, errors)
    assert len(errors) == sum(int(t) <= cycle*10+5 for t in re.findall(r"\[(\d+)\] %Error:", log))
    print(name, edge.groups(), errors)


cases = []
for mode in range(4):
    actual = (0, 28, 2, 28)[mode]
    ref = 28 if mode == 1 else 0
    cases.append((f"irq_mtvec_{mode}", ["+irq=134", f"+i3={0x30505073+(mode<<15):08x}"],
                  136, f"{actual:08x}/{ref:08x}", "00000000/00000000",
                  [(1095, 35), (1365, 24)] if mode >= 2 else []))
    s_actual = (0, 36, 2, 36)[mode]
    s_ref = 36 if mode == 1 else 0
    cases.append((f"irq_stvec_{mode}", ["+combined_irq", "+rise=145", "+i0=20000093",
                  "+i2=30309073", f"+i3={0x10505073+(mode<<15):08x}", "+i4=30200073"],
                  152, f"{s_actual:08x}/{s_ref:08x}", "00000200/00000200",
                  [(1525, 24)] if mode >= 2 else []))
    prior = [(1095, 39), (1365, 24)] if mode else []
    cases.append((f"irq_mepc_{mode}", ["+irq=161", f"+i3={0x34105073+(mode<<15):08x}", "+i4=30200073"],
                  163, "00000000/00000000", "00000000/00000000",
                  prior + ([(1635, 39)] if mode % 2 else [])))
for tick in (107, 108, 109):
    for fall in (False, True):
        args = [f"+rise={tick}"] if not fall else ["+rise=90", f"+fall={tick}"]
        actual = 512 if (tick <= 108) != fall else 0
        ref = 512 if (tick < 108) != fall else 0
        cases.append((f"irq_seip_{'fall' if fall else 'rise'}_{tick}",
                      ["+combined_irq", "+irq=107", "+i3=34005073", *args],
                      109, "00000000/00000000", f"{actual:08x}/{ref:08x}",
                      [(1095, 37), (1095, 51)] if tick == 108 else []))
with ThreadPoolExecutor(4) as pool:
    list(pool.map(check, cases))
