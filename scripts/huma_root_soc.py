"""Replay identical mappings across two Sv32 roots on the joined SoC."""
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1])
checker = Path("verification/reference/CheckerWithAction.sv").read_text().splitlines()
ports = [n for n, line in enumerate(checker, 1) if line.startswith("      assert(")]
assert len(ports) == 71 and "io_tlb_4_addr ==" in checker[ports[7] - 1]
trace = re.compile(r"cycle=(\d+) pc=(\w+) insn=(\w+) excp=(\d) irq=(\d) satp=(\w+) mode=(\w+) tlb4=(\w+)/(\w+) tlb5=(\w+)/(\w+)")


def test(row):
    levels, change, asid, global_bit, fence = row
    name = f"level{levels}_root{change}_asid{asid}_g{global_bit}_sfence{fence}"
    satp = 0x80000001 + change + (asid << 22)
    # MPP=S, mepc=0x40, x3=original satp and x4=replacement satp.
    ins = [0x10b7, 0x10d093, 0x30009073, 0x4000293, 0x34129073,
           0x800001b7, 0x118193, (satp & ~4095) | 0x237,
           ((satp & 4095) << 20) | 0x20213, 0x18019073, 0x30200073]
    ins += [0x13] * (16 - len(ins))
    ins += [0x18021073, 0x12000073 if fence else 0x100513, 0x200513, 0x300513, 0x6f]
    args = [str(root / "obj/VRootSoc"), "+verilator+error+limit+500",
            f"+pte={0xcb | global_bit << 5:08x}"]
    if levels == 2:
        args.append("+two_levels")
    args.extend(f"+i{i}={v:08x}" for i, v in enumerate(ins))
    log = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         text=True, timeout=90, check=True).stdout
    (root / f"{name}.log").write_text(log)
    seen = set()
    expected = []
    stale = change and (not asid or global_bit)
    for tick, pc, inst, excp, irq, sat, mode, dut, ref, child, child_ref in trace.findall(log):
        a = int(pc, 16)
        assert excp == irq == "0" and int(inst, 16) == ins[a // 4], (name, pc, inst)
        seen.add(a)
        if a < 64:
            continue
        assert mode == "1" and int(sat, 16) == satp, (name, pc, sat, mode)
        wrong = stale and (a == 68 or (a > 68 and not fence))
        base = 0x1000 if a == 64 or not change else 0x2000
        if wrong:
            expected.append((10 * int(tick) + 5, 7))
        assert int(dut, 16) == (4096 if wrong else base) and int(ref, 16) == base, (name, pc, dut, ref)
        if levels == 2:
            assert child == child_ref == "00003000", (name, pc, child, child_ref)
    assert set(range(0, 44, 4)) | {64, 68, 72} <= seen, (name, seen)
    errors = [(int(t), ports.index(int(n))) for t, n in
              re.findall(r"\[(\d+)\] %Error: CheckerWithAction.sv:(\d+):", log)]
    assert errors == expected and log.count("%Error:") == len(errors), (name, errors, expected)
    return f"{name} first={errors[:1]} count={len(errors)}"


with ThreadPoolExecutor(4) as pool:
    for line in pool.map(test, product((1, 2), (0, 1), (0, 1), (0, 1), (0, 1))):
        print(line)
