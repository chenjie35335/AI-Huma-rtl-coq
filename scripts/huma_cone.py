#!/usr/bin/env python3
"""Trace a named RV32 VerilRocq output, internal ID or checker assertion.

Example: scripts/huma_cone.py --checker 69 --depth 3
"""
import argparse
import collections
import hashlib
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
args = argparse.ArgumentParser(description=__doc__)
obj = args.add_mutually_exclusive_group(required=True)
obj.add_argument('--checker', type=int, choices=range(71), metavar='INDEX')
obj.add_argument('--signal', help='input or output name from HumaCircuit.json')
obj.add_argument('--id', type=int)
args.add_argument('--depth', type=int, default=2)
args.add_argument('--through-registers', action='store_true')
opt = args.parse_args()

folder = root / 'verification/dut'
info = json.loads((folder / 'HumaCircuit.json').read_bytes())
data = (folder / 'HumaCircuit.v').read_bytes()
if info['circuit_sha256'] != hashlib.sha256(data).hexdigest():
    raise SystemExit('Regenerate the circuit and manifest together.')
names = info['inputs'] | info['outputs']
labels = {key: name for name, (key, _) in names.items()}
labels.update({key: name for name, key in info['memories'].items()})
pending = collections.deque()
if opt.checker is not None:
    line = info['checker_lines'][opt.checker]
    ref = root / 'verification/reference/CheckerWithAction.sv'
    print(f'{ref.name}:{line}', ref.read_text().splitlines()[line-1].strip())
    for _, guard, pred, source, _ in info['properties']:
        if f'CheckerWithAction.sv:{line}.' in source:
            pending.extend([(guard, 0), (pred, 0)])
elif opt.signal is not None:
    if opt.signal not in names:
        args.error('Input or output name not found.')
    pending.append((names[opt.signal][0], 0))
else:
    pending.append((opt.id, 0))

rows = {}
for page in re.finditer(rb'^Definition ((?:inputs|outputs|cells)_\d+) := "(.*?)"%pstring\.', data, re.M | re.S):
    name = page[1].decode()
    for n, row in enumerate(page[2].splitlines()):
        match = re.search(rb'(\d+),\d+([!#=])$', row)
        rows[int(match[1])] = name, n, row

seen = {}
while pending:
    key, depth = pending.popleft()
    if key in seen:
        continue
    if key not in rows:
        args.error(f'Unknown signal {key}')
    page, _, row = rows[key]
    seen[key] = depth
    if depth < opt.depth and (row.endswith(b'=') or opt.through_registers):
        pending.extend((int(x), depth+1) for x in re.findall(rb'(\d+)v', row))

driver_file = root / 'build/huma_dut/drivers.tsv'
drivers = {}
if driver_file.exists():
    with driver_file.open() as trace:
        next(trace)
        for record in trace:
            key, width, op, name, source = record.rstrip('\n').split('\t', 4)
            if int(key) in seen:
                drivers[int(key)] = f'{op} {name} {source}'

for key, depth in seen.items():
    page, index, row = rows[key]
    prefix = '  '*depth
    print(f'{prefix}{key} {page}[{index}]', labels.get(key, ''), drivers.get(key, ''))
    if not page.startswith('inputs'):
        print(prefix + '  ' + row.decode())
