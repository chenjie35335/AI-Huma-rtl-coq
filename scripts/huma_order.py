#!/usr/bin/env python3
"""Generate candidate trie boundaries for the topological pass over DUT pages.
These hints are untrusted. Rocq compares each computed tree with the hint.
"""
from pathlib import Path
import argparse
import re

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--check", action="store_true", help="compare the stored table without writing")
args = parser.parse_args()

root = Path(__file__).resolve().parent.parent
s = (root / 'verification/dut/HumaCircuit.v').read_text()
pages = dict(re.findall(r'Definition ((?:inputs|cells)_\d+) := "([^"]*)"%pstring\.', s))
parts = dict(re.findall(r'Definition ((?:inputs|cells)_part\d+) := \[([^\]]+)\]', s))
groups = ['inputs'] + [f'cells_part{64*i}' for i in range(14)]
keys = {}
for group, name in enumerate(groups):
    body = re.search(rf'Definition {name} [^=]*= (.*)', s)[1]
    for part in ([name] if group else re.findall(r'\w+_part\d+', body)):
        for page in parts[part].split(';'):
            for line in pages[page].splitlines():
                k, op = re.search(r'(\d+),\d+([!=#])$', line).groups()
                tag = 0 if group == 0 else (1 if op != '=' else group+1)
                if int(k) in keys:
                    raise ValueError(f'duplicate destination {k}')
                if tag == 1 and group != 14:
                    raise ValueError(f'clocked row {k} outside the final group')
                keys[int(k)] = tag
if not keys or min(keys) <= 0 or max(keys) >= 2**19:
    raise ValueError('unexpected DUT key range')
owners = ''.join(chr(65 + keys.get(k, 25)) for k in range(max(keys)+1))
dest = root / 'proof/HumaDutInitialOrderTable.v'
text = f'''(* Untrusted witness from scripts/huma_order.py. *)
From Coq Require Import PrimString.
Definition phases := "{owners}"%pstring.
'''
if not dest.is_file() or dest.read_text() != text:
    if args.check:
        raise SystemExit(f'Stale table: {dest}')
    dest.write_text(text)
