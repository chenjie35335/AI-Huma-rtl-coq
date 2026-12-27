"""Compare M-mode MPRV page faults with and without the corresponding medeleg bit."""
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
    kind, access, mask = case
    name = f'deleg_{kind}_{access}_{mask}'
    # satp=0x80000001, mstatus=0x20800. Access virtual address 0x100.
    code = [(mask << 12)|0x237, 0x30221073, 0x800001b7, 0x118193, 0x18019073, 0x210b7, 0x80008093, 0x30009073,
            0x10002503 if access == 'lw' else 0x10302023, 0x6f]
    pte = 0xdf
    pointer = 0xc01
    args = [str(root/'obj/VRootSoc'), '+verilator+error+limit+500',
            f'+pte={pte:08x}', f'+pointer={pointer:08x}']
    if kind != 'super':
        args.append('+two_levels')
    args.extend(f'+i{i}={v:08x}' for i, v in enumerate(code))
    log = subprocess.run(args, capture_output=True, text=True, timeout=90, check=True).stdout
    (root/f'{name}.log').write_text(log)
    errors = [(int(t), ports.index(int(n))) for t, n in
              re.findall(r'\[(\d+)\] %Error: CheckerWithAction.sv:(\d+):', log)]
    match = re.search(r'cycle=(\d+) pc=00000020 insn=(\w+) excp=(.) irq=0', log)
    assert match and int(match[2], 16) == code[8] and match[3] == '1', name
    assert log.count('%Error:') == len(errors), name
    delegated = mask == (2 if access == 'lw' else 8)
    expected = {27, 33, 39, 40, 41, 45, 47, 48, 49} if delegated else set()
    assert {n for _, n in errors} == expected, (name, errors)
    if delegated:
        assert errors[0] == (10*int(match[1])+5, 27), (name, errors)
    return name, int(match[1]), sorted(expected)


cases = [(kind, access, mask) for kind in ('super','leaf') for access in ('lw','sw') for mask in (0, 2, 8)]
with ThreadPoolExecutor(4) as pool:
    for result in pool.map(run, cases):
        print(*result, flush=True)
