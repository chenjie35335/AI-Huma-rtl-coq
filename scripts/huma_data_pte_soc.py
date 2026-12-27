"""Run M-mode data accesses with MPRV and MPP=S on the joined RV32 SoC."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1])
lines = Path('verification/reference/CheckerWithAction.sv').read_text().splitlines()
ports = [n for n, line in enumerate(lines, 1) if line.startswith('      assert(')]
assert len(ports) == 71


def run(case):
    kind, access, bit = case
    name = f'data_{kind}_{access}_{bit}'
    # satp=0x80000001, mstatus=0x20800. Access virtual address 0x100.
    code = [0x800001b7, 0x118193, 0x18019073, 0x210b7, 0x80008093, 0x30009073,
            0x10002503 if access == 'lw' else 0x10302023, 0x6f]
    pte = 0xcf | (1 << bit if kind != 'ptr' else 0)
    pointer = 0xc01 | (1 << bit if kind == 'ptr' else 0)
    args = [str(root/'obj/VRootSoc'), '+verilator+error+limit+500',
            f'+pte={pte:08x}', f'+pointer={pointer:08x}']
    if kind != 'super':
        args.append('+two_levels')
    args.extend(f'+i{i}={v:08x}' for i, v in enumerate(code))
    log = subprocess.run(args, capture_output=True, text=True, timeout=90, check=True).stdout
    (root/f'{name}.log').write_text(log)
    errors = [(int(t), ports.index(int(n))) for t, n in
              re.findall(r'\[(\d+)\] %Error: CheckerWithAction.sv:(\d+):', log)]
    match = re.search(r'cycle=(\d+) pc=00000018 insn=(\w+) excp=(.) irq=0', log)
    assert match and int(match[2], 16) == code[6] and log.count('%Error:') == len(errors), name
    tick = int(match[1])
    assert int(match[3]) == int(kind != 'ptr' and bit == 4), name
    bad = bit in (30, 31) or (kind == 'ptr' and bit in (4, 6, 7))
    expected = {24, 25, 33, 39, 40, 41, 49} | ({17, 67} if access == 'lw' else {18})
    actual = {i for _, i in errors}
    assert actual == (expected if bad else set()), (name, actual)
    if bad:
        assert errors[0] == (10*tick+5, min(expected)), (name, errors[0])
    return name, tick, sorted(actual)


cases = [(kind, access, bit) for kind in ('super', 'ptr', 'leaf') for access in ('lw', 'sw')
         for bit in ((0, 4, 5, 6, 7, 8, 30, 31) if kind == 'ptr' else (0, 4, 30, 31))]
with ThreadPoolExecutor(4) as pool:
    for result in pool.map(run, cases):
        print(*result, flush=True)
