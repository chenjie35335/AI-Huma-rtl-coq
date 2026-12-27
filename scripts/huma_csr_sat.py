#!/usr/bin/env python3
"""Prove one-step CSR sampling and mask contracts against unmodified RV32 RTL.

pyosys 0.72 and scripts/huma_rv32.sh are prerequisites. All primary inputs
and initial state are unconstrained two-state values, including the write
buffer and asynchronous interrupt injection. The interrupt comparison with RiscvTrans
requires a granted interrupt without concurrent synchronous trap broadcasts.
The grant and ROB single-commit protocol are outside the CSR bank.
"""
from pathlib import Path
import argparse
import os
import sys
import re

os.chdir(Path(__file__).resolve().parents[1])
sys.path.insert(0, 'build/huma_deps')
from pyosys import libyosys as yosys

rtl = Path('build/rv32/rtl')
csr = rtl / 'backend/csr'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--addr', type=lambda s: int(s, 16), choices=range(0x1000),
                    metavar='HEX', help='compare CSR write and readback at this address')
addr = parser.parse_args().addr
suffix = '' if addr is None else f'-{addr:03x}'
out = Path(f'build/huma-csr-sat{suffix}.sv')
src = (csr / 'csr.sv').read_text()
inputs = re.findall(r'^  input\s+logic\s+(\[[^\]]+\])?\s*(\w+),', src, re.M)
assert len(inputs) == 27, inputs
# Architectural addresses in physical bank order, independent of ENT_REG.
regs = 'mtvec mepc mcause mie mip mtval mscratch mstatus mideleg medeleg sepc stvec scause sscratch stval satp mhartid misa'.split()
addresses = '305 341 342 304 344 343 340 300 303 302 141 105 142 140 143 180 f14 301'.split()
assert len(regs) == len(addresses) == 18
wordmask = dict(mie="32'haaa", mip="32'haaa", mideleg="32'h222", mstatus="32'h807ff9bb")
aliases = {'mie': ('104', "32'h222 & huma_csr_mideleg"),
           'mip': ('144', "32'h002 & huma_csr_mideleg"),
           'mstatus': ('100', "32'h800de133")}

def packed(prefix):
    return '{' + ', '.join(prefix + r for r in ['mode'] + regs) + '}'

def write_formulas():
    for i, (r, addr) in enumerate(zip(regs, addresses)):
        q = f'u_back.u_csr.regs[{i}]'
        base_mask = wordmask.get(r, "32'hffffffff")
        mask = f"idx == 12'h{addr} ? {base_mask} : "
        if r in aliases:
            a, m = aliases[r]
            mask += f"idx == 12'h{a} ? ({m}) : "
        mask += "32'h0"
        yield f"wire [31:0] mask_{r} = fire ? ({mask}) : 32'b0;"
        yield f"wire [31:0] rmw_{r} = (cmd == 2) ? (src | {q}) : (cmd == 3) ? (~src & {q}) : src;"
        # No CSR or alias shares a register with another CSR address hit
        # on the same cycle. A zero delegation mask suppresses all bits.
        a_hit = f" || idx == 12'h{aliases[r][0]}" if r in aliases else ''
        yield f"wire hit_{r} = fire && (idx == 12'h{addr}{a_hit});"
        yield f"wire [31:0] trap_{r} = u_back.u_csr.trap_wr_en[{i}] ? u_back.u_csr.trap_wr_val[{i}] : {q};"
        yield f"wire [31:0] merged_{r} = hit_{r} ? (({q} & ~mask_{r}) | (rmw_{r} & mask_{r})) : trap_{r};"
        if r == 'mip':
            yield """logic [31:0] predicted_mip;
always_comb begin
    predicted_mip = merged_mip;
    if (interrupt_inject_external_irq_pending_valid)
        predicted_mip[11] = interrupt_inject_external_irq_pending;
    if (interrupt_inject_supervisor_external_irq_pending_valid)
        predicted_mip[9] = interrupt_inject_supervisor_external_irq_pending;
    if (interrupt_inject_timer_irq_pending_valid)
        predicted_mip[7] = interrupt_inject_timer_irq_pending;
end"""
        else:
            yield f"wire [31:0] predicted_{r} = merged_{r};"
        yield f"wire ok_{r} = predicted_{r} == u_back.u_csr.u_regfile.regs_d[{i}];"

ports = '\n'.join(f'input logic {size} {name},' for size, name in inputs)
connect = ', '.join('.' + name for _, name in inputs)
checks = ' && '.join(f'ok_{r}' for r in regs)
reference = Path('verification/reference/CheckerWithAction.sv')
header = reference.read_text().split('module RiscvTrans(')[1].split(');')[0]
ref_inputs = re.findall(r'^  input\s+(?:\[[^\]]+\]\s*)?(\w+)', header, re.M)
assert ref_inputs and {'io_irqLines', 'io_now_pc', 'io_valid'} <= set(ref_inputs)
used = dict(io_valid="1'b1", io_irqLines="huma_csr_irq_lines", io_now_pc="rob_bcast_pc",
            io_now_privilege_mode="huma_csr_mode",
            io_fetch_0_data="16'h0073", io_fetch_1_data="upper")
used.update({'io_now_privilege_csr_' + r: 'huma_csr_' + r for r in regs})
if addr is not None:
    used.update(io_fetch_0_data='lower', io_fetch_1_data=f"{{12'h{addr:03x}, (immediate ? src[4:1] : 4'h0)}}", io_now_reg_1='src')
assert set(used) <= set(ref_inputs)
# The selected xRET / ECALL encoding is ignored by a pending IRQ.
pins = ', '.join('.{}({})'.format(name, used.get(name, "'0")) for name in ref_inputs)
all_csr = re.findall(r'^  output\s+\[31:0\]\s+io_next_privilege_csr_(\w+)', header, re.M)
assert set(regs) <= set(all_csr)
eqs = ' &&\n    '.join('ref_step.io_next_privilege_csr_{} == {}'.format(
    r, 'huma_csr_next_' + r if r in regs else "32'b0") for r in all_csr)
if addr is not None:
    write_test = f"""
// Use x1 as rs1 and x2 as rd. Immediate forms cover the full uimm field.
// The buffer source represents the operand already selected.
// Guard only the divergent read/WARL bits and simultaneous SEIP overwrite.
// The raw input to the command is available from the staged operand.
wire [31:0] raw_status = cmd == 1 ? src : cmd == 2 ?
    huma_csr_mstatus | src : huma_csr_mstatus & ~src;
wire status_ok = idx != 12'h300 ||
    ((huma_csr_mstatus & ~32'h7e19aa) == 0 &&
     (raw_status & 32'h8001e051) == 0 && raw_status[12:11] != 2);
wire sstatus_ok = idx != 12'h100 ||
    ((huma_csr_mstatus & 32'h80000011) == 0 &&
     ((raw_status ^ huma_csr_mstatus) & 32'h80018011) == 0 &&
     huma_csr_mstatus[12:11] != 2 && raw_status[14:13] != 3);
wire warl = status_ok && sstatus_ok &&
    (idx != 12'h302 || ((rmw_medeleg ^ huma_csr_medeleg) & ~32'hbbff) == 0) &&
    (idx != 12'h341 || ((rmw_mepc | huma_csr_mepc) & 3) == 0) &&
    (idx != 12'h141 || ((rmw_sepc | huma_csr_sepc) & 3) == 0) &&
    (idx != 12'h305 || !rmw_mtvec[1] && !huma_csr_mtvec[1]) &&
    (idx != 12'h301 || rmw_misa == huma_csr_misa);
wire no_seip_overwrite = !interrupt_inject_supervisor_external_irq_pending_valid ||
    (interrupt_inject_supervisor_external_irq_pending == merged_mip[9]);
wire admissible_write = legal && no_seip_overwrite && warl && !rob2csr_interrupt_resp &&
    !rob_bcast_ecall && !rob_bcast_sret && !rob_bcast_mret &&
    !rob_bcast_page_fault_inst && !rob_bcast_page_fault_store &&
    !rob_bcast_page_fault_load && !rob_bcast_illegal_inst && !rob_bcast_breakpoint &&
    !(|mg || |sg || |u) && (rob_bcast_pc[1:0] == 0) &&
    (huma_csr_mode == 3 || (huma_csr_mode == 1 && !huma_csr_satp[31] &&
      idx[9:8] == 1 && !(idx == 12'h180 && huma_csr_mstatus[20]))) &&
    (huma_csr_misa == 32'h40141103) && fire && idx == 12'h{addr:03x} &&
    (cmd != 0) && (!immediate || src < 32);
assign witness = admissible_write;
assign wr_ok = !admissible_write ||
    (!ref_step.io_event_intrNO && !ref_step.io_commit_exception && !huma_csr_trap &&
     compare_bank && ref_step.io_next_privilege_mode == huma_csr_next_mode &&
     ref_step.io_next_pc == rob_bcast_pc + 32'd4 &&
     ref_step.io_commit_rdAddr == 2 && ref_step.io_next_reg_2 == u_back.u_csr.pending_old);
"""
    outputs = 'input logic immediate, output logic wr_ok, witness'
else:
    write_test = ''
    outputs = 'output logic ok, irq_ok, cover_m, cover_s, sync_ok, cover_call_m, cover_call_s, cover_mret, cover_sret'
lower_decl = "wire [15:0] lower = {(immediate ? src[0] : 1'b1), immediate, cmd, 5'd2, 7'h73};" if addr is not None else ""
out.write_text(f"""
module CsrStep import ttg_cfg_pkg::*; (
{ports}
{outputs}
);
if (1) begin : u_back
  csr u_csr ({connect});
end
wire rob_bcast_exception = 0;
`include "huma_csr.svh"
wire fire = rob2csr_commit && u_back.u_csr.u_wbuf.we_q;
wire [11:0] idx = u_back.u_csr.u_wbuf.idx_q;
wire [1:0] cmd = u_back.u_csr.u_wbuf.wcmd_q;
wire [31:0] src = u_back.u_csr.u_wbuf.wdata_q;
{os.linesep.join(write_formulas())}

wire [577:0] now = {packed('huma_csr_')};
wire [577:0] nxt = {packed('huma_csr_next_')};
logic [577:0] sampled;
logic masks;
logic inductive;
wire legal = ((huma_csr_mideleg & ~32'h222) == 0) &&
             ((huma_csr_mie & ~32'haaa) == 0) &&
             ((u_back.u_csr.regs[4] & ~32'haaa) == 0);
always_ff @(posedge clk) begin
  sampled <= rst_n ? nxt : {{2'd3, 544'b0, 32'h40141103}};
  masks <= {checks};
  inductive <= !rst_n || legal;
end
{'logic ok, irq_ok, cover_m, cover_s, sync_ok, cover_call_m, cover_call_s, cover_mret, cover_sret;' if addr is not None else ''}
assign ok = (sampled == now) && masks && (!inductive ||
    (legal && (huma_csr_mip | {{20'b0, huma_csr_irq_lines}}) == u_back.u_csr.regs[4]));

wire [15:0] upper = rob_bcast_mret ? 16'h3020 : rob_bcast_sret ? 16'h1020 : 16'h0;
{lower_decl}
RiscvTrans ref_step ({pins});
wire [11:0] enabled = u_back.u_csr.regs[4][11:0] & huma_csr_mie[11:0];
wire allow_m = (huma_csr_mode != 3) || huma_csr_mstatus[3];
wire allow_s = (huma_csr_mode == 0) || (huma_csr_mode == 1 && huma_csr_mstatus[1]);
wire [11:0] mg = allow_m ? (enabled & 12'h888) : 0;
wire [11:0] sg = allow_s ? (enabled & 12'h222) : 0;
wire [11:0] u = allow_m ? (enabled & 12'h222 & ~huma_csr_mideleg[11:0]) : 0;
// Same domain as HumaCsr.irq_agreement. M wins over every S source.
wire priority_ok = |mg ? !(mg[11] && (mg[3] || mg[7])) :
                   (!(|u) && (sg[9] || !(sg[1] && sg[5])));
wire coherent = !(interrupt_inject_supervisor_external_irq_pending_valid &&
    (interrupt_inject_supervisor_external_irq_pending != huma_csr_mip[9]));
wire clean_grant = rob2csr_interrupt_resp && !rob2csr_commit && !rob_bcast_ecall &&
    !rob_bcast_page_fault_inst && !rob_bcast_page_fault_store &&
    !rob_bcast_page_fault_load && !rob_bcast_illegal_inst && !rob_bcast_breakpoint;
wire [31:0] vector = |mg ? huma_csr_mtvec : huma_csr_stvec;
wire compare_irq = legal && clean_grant && priority_ok && coherent &&
                   !rob_bcast_pc[0] && !vector[1] && (|mg || |sg);
assign cover_m = compare_irq && |mg;
assign cover_s = compare_irq && !(|mg);
wire compare_bank = {eqs};
assign irq_ok = (!legal || (u_back.u_csr.csr2rob_interrupt_req == (|mg || |sg))) &&
    (!compare_irq ||
       (huma_csr_trap && ref_step.io_commit_exception && |ref_step.io_event_intrNO &&
        compare_bank && (ref_step.io_next_privilege_mode == huma_csr_next_mode) &&
        (ref_step.io_next_pc == u_back.u_csr.csr2front_trap_pc)));

// Returned PCs must be aligned in RV32IM, the old DUT does not mask EPC.
// A non-IRQ ECALL uses the raw tvec, hence requires a direct-mode vector.
wire sync_domain = legal && coherent && !rob2csr_interrupt_resp &&
    !rob2csr_commit && !rob_bcast_page_fault_inst && !rob_bcast_page_fault_store &&
    !rob_bcast_page_fault_load && !rob_bcast_illegal_inst && !rob_bcast_breakpoint &&
    !(|mg || |sg || |u) && (rob_bcast_pc[1:0] == 0) &&
    (huma_csr_mode == 3 || (huma_csr_mode != 2 && !huma_csr_satp[31]));
wire call_s = (huma_csr_mode == 1 && huma_csr_medeleg[9]) ||
              (huma_csr_mode == 0 && huma_csr_medeleg[8]);
wire call_domain = sync_domain && rob_bcast_ecall && !rob_bcast_mret && !rob_bcast_sret;
assign cover_call_m = call_domain && !call_s && (huma_csr_mtvec[1:0] == 0) &&
    !(huma_csr_mode == 3 && huma_csr_medeleg[8]);
assign cover_call_s = call_domain && call_s && (huma_csr_stvec[1:0] == 0);
assign cover_mret = sync_domain && rob_bcast_mret && !rob_bcast_ecall && !rob_bcast_sret &&
    (huma_csr_mode == 3) && (huma_csr_mepc[1:0] == 0) &&
    (!huma_csr_mstatus[17] || huma_csr_mstatus[12:11] == 3);
assign cover_sret = sync_domain && rob_bcast_sret && !rob_bcast_ecall && !rob_bcast_mret &&
    (huma_csr_mode == 3 || (huma_csr_mode == 1 && !huma_csr_mstatus[22])) &&
    (huma_csr_sepc[1:0] == 0) && !huma_csr_mstatus[17];
assign sync_ok = !(cover_call_m || cover_call_s || cover_mret || cover_sret) ||
    (!ref_step.io_event_intrNO && ref_step.io_commit_exception == rob_bcast_ecall &&
     (huma_csr_trap == rob_bcast_ecall) && compare_bank &&
     ref_step.io_next_privilege_mode == huma_csr_next_mode &&
     ref_step.io_next_pc == (rob_bcast_ecall ? u_back.u_csr.csr2front_trap_pc : u_back.u_csr.csr2front_epc));
{write_test}
endmodule
""")
files = [rtl / 'common' / (name + '.sv') for name in ('ttg_cfg_pkg', 'ttg_first_set', 'ttg_onehot_mux')]
files += [csr / 'csr_pkg.sv'] + sorted(f for f in csr.glob('*.sv') if f.name != 'csr_pkg.sv') + [reference, out]
design = yosys.Design()
for command in (
    'read_slang -DSYNTHESIS -Wno-unconnected-output-port --top CsrStep --no-implicit-memories -Iverification/rtl ' + ' '.join(map(str, files)),
    'hierarchy -top CsrStep', 'opt -fast' if addr is not None else 'opt -full', 'check -assert',
    *(('sat -seq 1 -prove witness 0 -falsify -show witness',
       'sat -seq 1 -prove wr_ok 1 -verify -timeout 120') if addr is not None else (
    # Negated cover points must be falsifiable. Yosys prints FAIL when a
    # witness is found. -falsify makes an unreachable guard a command error.
    *(f'sat -seq 1 -prove cover_{c} 0 -falsify -timeout 60 -show cover_{c}'
      for c in ['m', 's', 'call_m', 'call_s', 'mret', 'sret']),
    'sat -seq 1 -prove sync_ok 1 -verify -timeout 120',
    'sat -seq 1 -prove irq_ok 1 -verify -timeout 120',
    'sat -seq 2 -prove-skip 1 -prove ok 1 -verify -timeout 120'))
):
    yosys.run_pass(command, design)
