"""Warm the DTLB before replacing satp, then force a data page fault."""
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1])
lines = Path('verification/reference/CheckerWithAction.sv').read_text().splitlines()
ports = [n for n, line in enumerate(lines, 1) if line.startswith('      assert(')]
assert len(ports) == 71 and 'io_tlb_1_addr ==' in lines[ports[3]-1]


def run(case):
    levels, access, change, fence = case
    name = f'faultroot_{levels}_{access}_change{change}_fence{fence}'
    # LW loses MXR on an execute-only leaf. SW targets a read-only leaf.
    code = [0x800001b7, 0x118193, 0x18019073, 0xa10b7 if access=="lw" else 0x210b7, 0x80008093, 0x30009073,
            0x10002583, (change << 20) | 0x18193, 0x18019073]
    if access == 'lw':
        code += [0x210b7, 0x80008093, 0x30009073]
    if fence:
        code.append(0x12000073)
    pc = 4*len(code)
    code += [0x10002503 if access == 'lw' else 0x10302023, 0x6f]
    args = [str(root/'obj/VRootSoc'), '+verilator+error+limit+500', '+pte=c9' if access=='lw' else '+pte=c3']
    if levels == 2:
        args.append('+two_levels')
    args.extend(f'+i{i}={v:08x}' for i, v in enumerate(code))
    log = subprocess.run(args, capture_output=True, text=True, timeout=90, check=True).stdout
    (root/f'{name}.log').write_text(log)
    errors = [(int(t), ports.index(int(n))) for t, n in
              re.findall(r'\[(\d+)\] %Error: CheckerWithAction.sv:(\d+):', log)]
    assert 'pc=00000018 insn=10002583 excp=0 irq=0' in log, name
    ticks = re.findall(fr'cycle=(\d+) pc={pc:08x} insn={code[-2]:08x} excp=1 irq=0 satp={0x80000001+change:08x}', log)
    assert ticks and log.count('%Error:') == len(errors), name
    expected = [(10*int(tick)+5, 3) for tick in ticks] if change and not fence else []
    assert errors == expected, (name, errors, expected)
    return name, errors


with ThreadPoolExecutor(4) as pool:
    for row in pool.map(run, product((1, 2), ('lw', 'sw'), (0, 1), (0, 1))):
        print(*row, flush=True)
