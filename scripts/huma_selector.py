#!/usr/bin/env python3
"""Check the selector fanout on the generated, topologically ordered Pfv equations."""
import argparse
import hashlib
import json
import re
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def rows(text, section):
    # Verify the page order used by packed_circuit, including the chunk lists.
    parts = re.findall(r'Definition (' + section + r'_part\d+) := \[(.*?)\]\.', text)
    order = [key for key, _ in parts]
    if section == 'cells':
        chunks = re.findall(r'Definition (chunk\d+) : list PrimString.string := List.concat \[(.*?)\]\.', text)
        require([x for _, group in chunks for x in group.split(';')] == order, 'cell parts')
        expr = ' ++ '.join(key for key, _ in chunks)
    else:
        expr = 'List.concat [' + ';'.join(order) + ']'
    require(f'Definition {section} := {expr}.' in text, section + ' concatenation')
    keys = [key for _, group in parts for key in group.split(';')]
    pages = re.finditer(r'Definition ' + section + r'_(\d+) := "([^"]*)"%pstring\.', text)
    total = 0
    for index, page in enumerate(pages):
        total += 1
        require(keys[index] == f"{section}_{index}", "unexpected page order")
        require(int(page[1]) == index, f"unexpected page {page[1]}")
        for line in page[2].splitlines():
            target = re.search(r'(\d+),(\d+)([!#=])$', line)
            require(target, f"invalid equation {line[:50]}")
            yield int(target[1]), int(target[2]), target[3], set(map(int, re.findall(r'(\d+)v', line)))

    require(total == len(keys), "missing pages")


def check(root, sources):
    folder = root / 'verification/dut'
    manifest = json.loads((folder / 'HumaCircuit.json').read_text())
    path = folder / 'HumaCircuit.v'
    require(digest(path) == manifest['circuit_sha256'], 'circuit digest mismatch')
    if sources:
        pins = json.loads((folder / 'HumaSources.json').read_text())
        for name, expected in pins.items():
            require(digest(root / name) == expected, f'stale source {name}')
        print(f'{len(pins)} source hashes verified')
    text = path.read_text()
    selector, width = manifest['inputs']['huma_sel']
    require(width == 3, 'expected three selector bits')
    known = {key: w for key, w, _, _ in rows(text, 'inputs')}
    require(f'Definition selector_id := {selector}.' in text, 'wrong selector id')
    require('Definition assume_ports : list (Z * Z) := List.concat [].' in text, 'unexpected assumptions')
    counts = manifest['stats']
    require(len(known) == counts['input_count'] and known.get(selector) == 3, 'input mismatch')
    # Every old register and RAM value is independent at the start of the
    # cycle. Check that its next value and every RAM write address stay so.
    clocked = {key: w for key, w, op, _ in rows(text, 'cells') if op != '='}
    require(len(clocked) == counts['clocked'] and not (known.keys() & clocked.keys()), 'state mismatch')
    known.update(clocked)
    dependent = {selector}
    state_writes = set()
    for count, (key, w, op, refs) in enumerate(rows(text, 'cells'), 1):
        require(refs <= known.keys(), f'unknown or forward reference at {key}')
        if op == '=':
            require(key not in known, f'repeated driver {key}')
            known[key] = w
            if refs & dependent:
                dependent.add(key)
        else:
            require(key not in state_writes, f'duplicate state update {key}')
            state_writes.add(key)
            require(not refs & dependent, f'selector reaches state update {key}')
    require(count == counts['equations'] and state_writes == clocked.keys(), 'incomplete equation scan')
    outputs = {}
    for key, w, op, refs in rows(text, 'outputs'):
        require(op == '=' and refs <= known.keys() and key not in outputs, f'invalid output {key}')
        outputs[key] = bool(refs & dependent)
    require(len(outputs) == counts['output_count'], 'output count')
    checks = [(int(g), int(p)) for group in re.findall(r'Definition assert_ports_\d+ := \[(.*?)\]\.', text)
              for g, p in re.findall(r'\((\d+),(\d+)\)', group)]
    require(checks == [(g, p) for kind, g, p, *_ in manifest['properties'] if kind == 'assert'],
            'assertion mapping')
    require(len(checks) == 146 and len(manifest['checker_lines']) == 71, 'unexpected assertion count')
    affected = [i for i, (g, p) in enumerate(checks) if outputs[g] or outputs[p]]
    checker_rows = sorted(int(m[1]) for _, _, _, src, _ in manifest['properties']
                          if (m := re.search(r'CheckerWithAction\.sv:(\d+)\.', src)))
    listed = [i for i, line in enumerate((root / 'verification/reference/CheckerWithAction.sv').read_text().splitlines(), 1)
              if re.match(r'\s*assert\(', line)]
    require(checker_rows == listed == manifest['checker_lines'], 'checker source mapping')
    require(affected == list(range(71)), 'incorrect assertion fanout')
    names = [name for name, (key, _) in manifest['outputs'].items()
             if outputs[key] and not name.startswith('assert_')]
    require(names == ['huma_sel'], f'unexpected selector fanout {names[:10]}')
    print(f'{count} equations, {len(clocked)} state updates, no selector-to-state path')
    print(f'{len(affected)} of {len(checks)} assertion cones use the selector')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sources', action='store_true', help='also compare the local joined RTL inputs')
    check(Path(__file__).resolve().parents[1], parser.parse_args().sources)
