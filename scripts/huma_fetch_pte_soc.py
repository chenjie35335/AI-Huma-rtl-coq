"""Check Sv32 PTE boundaries on the joined RV32 SoC from reset."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1])
checker = Path("verification/reference/CheckerWithAction.sv").read_text().splitlines()
ports = [n for n, line in enumerate(checker, 1) if line.startswith("      assert(")]
assert len(ports) == 71


def run(case):
    kind, bit, trap = case
    name = f"fetch_{kind}_{bit}_trap{trap}"
    # S-mode at 0x40, identity mapping. ECALL exercises synchronous retirement.
    ins = [0x10b7, 0x10d093, 0x30009073, 0x4000293, 0x34129073,
           0x800001b7, 0x118193, 0x18019073, 0x30200073]
    ins += [0x13] * (16 - len(ins))
    ins += [0x73 if trap else 0x100513, 0x6f]
    leaf = 0xcb | (1 << bit if kind != "pointer" else 0)
    pointer = 0xc01 | (1 << bit if kind == "pointer" else 0)
    args = [str(root / "obj/VRootSoc"), "+verilator+error+limit+500",
            f"+pte={leaf:08x}", f"+pointer={pointer:08x}"]
    if kind != "superpage":
        args.append("+two_levels")
    args.extend(f"+i{i}={v:08x}" for i, v in enumerate(ins))
    log = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                         text=True, timeout=90, check=True).stdout
    (root / f"{name}.log").write_text(log)
    ticks = [int(t) for t in re.findall(r"cycle=(\d+) pc=00000040 ", log)]
    errors = [(int(t), ports.index(int(n))) for t, n in
              re.findall(r"\[(\d+)\] %Error: CheckerWithAction.sv:(\d+):", log)]
    assert ticks and log.count("%Error:") == len(errors), name
    bad = bit in (30, 31) or (kind == "pointer" and bit in (4, 6, 7))
    expected = ({10, 40, 41} if trap else {10, 24, 25, 27, 33, 39, 40, 41, 49, 67}) if bad else set()
    actual = {i for _, i in errors}
    assert actual == expected, (name, actual, expected)
    if bad:
        assert errors[0] == (10*ticks[0]+5, 10), (name, errors[0])
    insn = ins[16]
    assert f"pc=00000040 insn={insn:08x} excp={trap} irq=0" in log, name
    return name, ticks[0], sorted(actual)


cases = [(kind, bit, trap) for trap in (0, 1) for kind in ("superpage", "leaf", "pointer")
         for bit in ((0, 4, 5, 6, 7, 8, 30, 31) if kind == "pointer" else (0, 30, 31))]
with ThreadPoolExecutor(4) as pool:
    for result in pool.map(run, cases):
        print(*result, flush=True)
