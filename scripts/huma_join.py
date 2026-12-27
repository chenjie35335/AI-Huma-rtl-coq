#!/usr/bin/env python3
"""Select one complete retirement action for a single shared checker."""
import os
import re
from pathlib import Path

os.chdir(Path(__file__).resolve().parents[1])
out = Path('build/huma_join')
out.mkdir(parents=True, exist_ok=True)
for top, include in [('core_top', 'observe'), ('soc_top', 'action')]:
    text = Path(f'build/rv32/rtl/core/{top}/{top}.sv').read_text()
    assert text.count('endmodule') == 1
    if top == 'core_top':
        assert text.count('\n);') == 1
        text = text.replace('\n);', '\n`include "huma_walk_inputs.svh"\n);')
    else:
        # A free verification input. It never drives the DUT or its history.
        assert text.count('\n);') == 1
        text = text.replace('\n);', ',\n  input logic [$clog2(COMMIT_WIDTH)-1:0] huma_sel\n);')
    marker = 'endmodule' if top == 'core_top' else '  core_top u_core'
    assert text.count(marker) == 1
    (out / f'{top}.sv').write_text(text.replace(marker, f'`include "huma_{include}.svh"\n' + marker))

# Slang requires declaration before first reference. Move only the declaration.
dcache = Path('build/rv32/rtl/memsys/dcache/dcache.sv').read_text()
decl, = [line for line in dcache.splitlines(True) if 'pend_valid, retry_busy;' in line]
(out / 'dcache.sv').write_text(dcache.replace(decl, '').replace('  // boundary 1-bit', decl + '  // boundary 1-bit'))

csr = 'mtvec mepc mcause mie mip mtval mscratch mstatus mideleg medeleg sepc stvec scause sscratch stval satp mhartid misa'.split()
absent = set('mvendorid marchid mimpid mconfigptr mcounteren mstatush medelegh menvcfg menvcfgh mseccfg mseccfgh mcycle minstret mcycleh minstreth mcountinhibit scounteren senvcfg scountinhibit stimecmp stimecmph'.split())
ports = dict(clock='clk_cpu', reset='!rst_n', io_instCommit_valid='huma_retired[k]',
    io_instCommit_inst='inst', io_instCommit_pc='pc', io_instCommit_npc='npc',
    io_instCommit_excp='huma_q_exception', io_interrupt='huma_q_interrupt',
    io_irqLines='huma_q_irq_lines', io_writeback_rs1Addr='rs1', io_writeback_rs2Addr='rs2',
    io_writeback_rs1Data='src1', io_writeback_rs2Data='src2',
    io_writeback_rdWen='u_core.huma_gpr_we[k]', io_writeback_rdAddr='u_core.huma_gpr_rd[k]',
    io_writeback_rdData='u_core.huma_gpr_wdata[k]', io_mem_read_valid='rv',
    io_mem_read_addr='ra', io_mem_read_data='rd', io_mem_read_memWidth='rw',
    io_mem_write_valid='wv', io_mem_write_addr='wa', io_mem_write_data='wd',
    io_mem_write_memWidth='ww', io_fetchPA_valid='fetch_ok', io_fetchPA_bits='ipa',
    io_fence_instruction='fence_i', io_fence_translation='sfence', io_fence_allVA='sfence',
    io_fence_allASID='sfence', io_fence_vpn="'0", io_fence_asid="'0", io_fence_order='{16{fence}}')
for i in range(2):
    ports[f'io_fetch_{i}_data'] = f'fetched[{16*i+15}:{16*i}]'
    ports[f'io_fetch_{i}_fault'] = "1'b0"  # I-cache has no access-fault response
    for field in ('valid', 'addr'):
        ports[f'io_fetch_{i}_{field}'] = ''  # outputs from reference
for i in range(6):
    for field in ('valid', 'addr', 'data'):
        ports[f'io_tlb_{i}_{field}'] = f'pte_{field}[{i}]'

regs = dict(irq_lines=12, interrupt=1, exception=1)
for name in ['mode'] + csr:
    regs[name] = regs['next_' + name] = 2 if name == 'mode' else 32
    key = 'mode' if name == 'mode' else 'csr_' + name
    ports['io_privilege_' + key] = 'huma_q_' + name
    ports['io_nextPrivilege_' + key] = f'last_slot ? huma_q_next_{name} : huma_q_{name}'
with (out / 'huma_privilege.svh').open('w') as f:
    for name, width in regs.items():
        bits = f'[{width-1}:0] ' if width > 1 else ''
        print(f'logic {bits}huma_q_{name};', file=f)
    print('always_ff @(posedge clk_cpu) begin', file=f)
    for name in regs:
        print(f'  huma_q_{name} <= u_core.huma_csr_{name};', file=f)
    print('end', file=f)

header = Path('verification/reference/CheckerWithAction.sv').read_text().split('module CheckerWithAction(')[1].split(');')[0]
lines = [line.split('//')[0].strip().rstrip(',') for line in header.splitlines() if line.strip()]
bindings = []
declarations = []
lane_assigns = []
for line in lines:
    name = line.split()[-1]
    if name in ports:
        value = ports.pop(name)
    else:
        match = re.fullmatch(r'io_(?:nextPrivilege|privilege)_csr_(\w+)', name)
        if not match or not (match[1] in absent or re.fullmatch(
                r'(pmpaddr|pmpcfg|mhpmcounterh?|mhpmeventh?)_\d+', match[1])):
            raise ValueError(f'Unmapped checker port {line}')
        value = "'0"
    assert bool(value) == line.startswith('input'), line
    # Only clock/reset, constant tie-offs and the common pre-step state
    # bypass selection. In particular last_slot is evaluated per lane.
    if value and value not in ("'0", "1'b0", 'clk_cpu', '!rst_n') and not value.startswith('huma_q_'):
        width = line.split()[1:-1]
        assert not width or (len(width) == 1 and re.fullmatch(r'\[\d+:0\]', width[0])), line
        bus = 'huma_slot_' + name
        declarations.append(' '.join(['wire', *width, bus, '[COMMIT_WIDTH];']))
        lane_assigns.append(f'assign {bus}[k] = {value};')
        value = f'{bus}[huma_sel]'
    bindings.append(f'  .{name}({value})')
if ports:
    raise ValueError(f'Checker lost ports {list(ports)}')
(out / 'huma_slot_wires.svh').write_text('\n'.join(declarations) + '\n')
(out / 'huma_slot_assign.svh').write_text('\n'.join(lane_assigns) + '\n')
(out / 'huma_checker_ports.svh').write_text('CheckerWithAction checker_i (\n' + ',\n'.join(bindings) + '\n);\n')
print(f'One checker, {len(bindings)} ports, {len(lane_assigns)} selected fields')
