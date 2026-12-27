#!/usr/bin/env python3
"""Elaborate the joined SoC and verify the shared checker topology."""
import subprocess
from pathlib import Path
import os
import pyslang

os.chdir(Path(__file__).resolve().parents[1])
subprocess.run(['scripts/huma_join.py'], check=True)
rtl = Path('build/rv32/rtl')
files = sorted(rtl.rglob('*.sv'), key=lambda p: (p.name != 'ttg_cfg_pkg.sv', not p.name.endswith('_pkg.sv'), p))
sources = [Path('build/huma_join') / p.name if p.name in ('core_top.sv', 'soc_top.sv', 'dcache.sv') else p for p in files]
sources.append(Path('verification/reference/CheckerWithAction.sv'))
d = pyslang.driver.Driver()
d.addStandardArgs()
args = ('slang --top soc_top -DTTG_EBREAK_TRAP -DHUMA_PC_CONTINUITY -DHUMA_WALK '
        '-Iverification/rtl -Ibuild/huma_join -Ibuild/rv32/rtl/common '
        '-Wno-index-oob -Wno-multiple-always-assigns ')
if not (d.parseCommandLine(args + ' '.join(map(str, sources))) and d.processOptions()
        and d.parseAllSources()):
    raise SystemExit(1)
c = d.createCompilation()
d.reportCompilation(c, False)
if not d.reportDiagnostics(False):
    raise SystemExit(1)

# Inspect the elaborated hierarchy so a checker inside the generate loop
# cannot silently turn into eight instances again.
top, = c.getRoot().topInstances
instances = []
def visit(node):
    if isinstance(node, pyslang.ast.InstanceSymbol):
        if node.definition.name == 'CheckerWithAction':
            instances.append(node)
        return pyslang.ast.VisitAction.Skip

top.body.visit(visit)
checker, = instances
assert checker.hierarchicalPath == 'soc_top.checker_i'
sel = top.body.find('huma_sel')
lanes = len(top.body.find('g_huma_action').entries)
assert lanes == 8 == 1 << sel.type.bitWidth
selected = set()
for conn in checker.portConnections:
    expr = conn.expression
    if isinstance(expr, pyslang.ast.ElementSelectExpression):
        assert expr.selector.getSymbolReference() == sel, conn.port.name
        assert expr.value.getSymbolReference().name == 'huma_slot_' + conn.port.name
        selected.add(conn.port.name)
assert len(selected) == 65, selected
print(f'Checked {lanes} lanes, {len(selected)} fields on one shared selector, one checker')
