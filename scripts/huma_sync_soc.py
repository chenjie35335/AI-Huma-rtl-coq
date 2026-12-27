"""First synchronous exception, keeping all errors up to and including that edge."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1])
ports = [i for i, line in enumerate(Path("verification/reference/CheckerWithAction.sv")
         .read_text().splitlines(), 1) if line.startswith("      assert(")]
assert len(ports) == 71
cases = []
for mode in range(4):
    cases.append((f"sync_m_{mode}", [0x30505073 + (mode << 15), 0x73], [],
                  55, mode, ([(28, 35)] if mode > 1 else []) + ([(55, 24)] if mode else [])))
    cases.append((f"sync_s_{mode}", [0x10000093, 0x30209073, 0x10505073 + (mode << 15),
                  0x341a5073, 0x30200073, 0x73], [], 154, mode, [(154, 24)] if mode else []))
for t in (26, 27, 28):
    for rising in (True, False):
        args = [f"+rise={t}"] if rising else ["+rise=0", f"+fall={t}"]
        cases.append((f"sync_seip_{t}_{rising}", [0x73], args, 28, 0,
                      [(28, 37), (28, 51)] if t == 27 else []))
cases.extend([
    ("sync_mdeleg", [0x30225073, 0x399020f3], [], 55, 0,
     [(55, n) for n in (27, 33, 39, 40, 45, 47, 48, 49)]),
    ("sync_ecall", [0x10000093, 0x30209073, 0x73], [], 73, 0, [(73, 40)]),
    ("sync_break", [0x13, 0x100073], [], 46, 0, [(46, 41)]),
    ("sync_break_zero", [0x100073], [], 28, 0, []),
    ("sync_odd", [0x3410d073, 0x30200073], [], 82, 0, [(28, 39), (55, 24), (82, 39), (82, 41)])])


def check(row):
    name, rom, args, tick, npc, expected = row
    args = args + [f"+i{i}={w:08x}" for i, w in enumerate(rom)]
    log = subprocess.run([str(root/"obj/VIdleSoc"), "+verilator+error+limit+100", *args],
                         text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         timeout=90, check=True).stdout
    (root / f"{name}.log").write_text(log)
    events = re.findall(r"cycle=(\d+) pc=\w+ insn=\w+ excp=1 irq=0 NPC=(\S+)", log)
    errors = [(int(t)//10, ports.index(int(n))) for t, n in
              re.findall(r"\[(\d+)\] %Error: CheckerWithAction.sv:(\d+):", log)
              if int(t) <= tick*10+5]
    print(name, events[:1], errors)
    assert events and events[0] == (str(tick), f"{npc:08x}/00000000"), name
    assert errors == expected, (name, errors)
    assert sum(int(t) <= tick*10+5 for t in re.findall(r"\[(\d+)\] %Error:", log)) == len(errors)


with ThreadPoolExecutor(5) as pool:
    list(pool.map(check, cases))
