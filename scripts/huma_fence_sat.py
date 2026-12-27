#!/usr/bin/env python3
"""Exhaustively check the IDU and compact ROB side of HumaFence.v.

Flip-flop outputs become unconstrained cutpoints. This preserves the
combinational cone while excluding unreachable-state reasoning. The
three decode patterns are the conclusions of HumaFenceDecode.v. Also check
RiscvTrans in Bare mode (U/S/M, both TVM settings) without IRQs or fetch faults. No link
between an instruction at decode and the ROB payload is assumed or proved.
"""
import os
from pathlib import Path
import sys
import re

os.chdir(Path(__file__).resolve().parents[1])
sys.path.insert(0, 'build/huma_deps')
from pyosys import libyosys as yosys

rtl = Path('build/rv32/rtl')
rob = rtl / 'backend/rob'
ref = Path('verification/reference/CheckerWithAction.sv')
header = ref.read_text().split('module RiscvTrans(')[1].split(');')[0]
ports = re.findall(r'^  input\s+(?:\[[^\]]+\]\s*)?(\w+)', header, re.M)
pins = dict(io_valid="1'b1", io_now_pc="32'h80001000", io_now_privilege_mode="mode",
            io_now_privilege_csr_mstatus="{11'b0, tvm, 20'b0}",
            io_fetch_0_data="inst[15:0]", io_fetch_1_data="inst[31:16]")
assert set(pins) <= set(ports)
connections = ',\n'.join(f'.{p}({pins.get(p, "0")})' for p in ports)
top = Path('build/huma-fence-sat.sv')
top.write_text("""module FenceSAT import ttg_cfg_pkg::*; import rob_pkg::*; (
  input logic clk, rst_n, dec_mispred, interrupt_req, committed_store_pending, front_stall,
  input logic [ROB_IDX_WIDTH-1:0] dec_redirect_rob_idx,
  input logic [3:0] bpu_upd_free, bpu_tq_free,
  input logic [ROB_XLEN-1:0] ftq_resp_pc,
  input logic [ROB_BANK_NUM-1:0] dis_fire,
  input rob_entry_t dis_uop [ROB_BANK_NUM],
  input rob_wb_t wb [ISSUE_WIDTH],
  input logic [31:0] inst,
  input logic [1:0] mode,
  input logic tvm,
  output logic decode_ok, retire_ok, cover_plain, cover_insn, cover_sfence, cover_interrupt,
  output logic reserved_decode, user_sfence, tvm_sfence
);
  wire [4:0] kind;
  wire illegal;
  idu_ctrl_decode u_decode (.inst, .uop_type(kind), .illegal_inst(illegal));
  wire plain = (inst & 32'h707f) == 32'hf;
  wire insn = (inst & 32'h707f) == 32'h100f;
  wire sfence = (inst & 32'hfe007fff) == 32'h12000073;
  RiscvTrans spec(""" + connections + """);
  wire denied = mode == 0 || (mode == 1 && tvm);
  assign decode_ok =
      (mode == 2 || !(plain || insn || sfence) ||
       spec.io_commit_exception == (sfence && denied)) &&
      (mode == 2 || !sfence || spec.io_fence_translation == !denied) &&
      (!spec.io_fence_instruction || insn) &&
      (!spec.io_fence_translation || sfence) &&
      (!(|spec.io_fence_order) || plain) &&
      (!plain || (!illegal && kind == ITYPE_FENCE)) &&
      (!insn || (!illegal && kind == ITYPE_FENCE_I)) &&
      (!sfence || (!illegal && kind == ITYPE_SFENCE_VMA));
  // RV32IM: this reserved funct3 has no matching reference FENCE operation.
  assign reserved_decode = mode == 3 && inst == 32'h0000200f && !illegal && kind == ITYPE_FENCE &&
      spec.io_commit_exception && spec.io_next_privilege_csr_mcause == 2;
  wire deny_mismatch = inst == 32'h12000073 && !illegal && kind == ITYPE_SFENCE_VMA &&
      spec.io_commit_exception && spec.io_next_privilege_csr_mcause == 2 &&
      !spec.io_fence_translation;
  assign user_sfence = mode == 0 && deny_mismatch;
  assign tvm_sfence = mode == 1 && tvm && deny_mismatch;
  wire [ROB_BANK_NUM-1:0] commit_valid;
  rob_entry_t commit_uop [ROB_BANK_NUM];
  wire bcast_exception, bcast_fence, bcast_fence_i, bcast_interrupt;
  rob_core_cpt u_rob (.clk, .rst_n, .dec_mispred, .dec_redirect_rob_idx, .interrupt_req,
      .committed_store_pending, .front_stall, .bpu_upd_free, .bpu_tq_free, .ftq_resp_pc,
      .dis_fire, .dis_uop, .wb, .commit_valid, .commit_uop, .bcast_exception,
      .bcast_fence, .bcast_fence_i, .bcast_interrupt);
  wire [ROB_BANK_NUM-1:0] retired_fence;
  for (genvar i=0;i<ROB_BANK_NUM;i++)
    assign retired_fence[i] = commit_valid[i] && rob_is_fence_inst(commit_uop[i]);
  wire normal = commit_valid[0] && !bcast_exception;
  assign retire_ok =
    (!(|retired_fence) || (commit_valid == 1 && (!committed_store_pending || bcast_interrupt))) &&
    (!bcast_interrupt || bcast_exception) &&
    (bcast_fence == (normal && commit_uop[0].itype == ITYPE_SFENCE_VMA)) &&
    (bcast_fence_i == (normal && commit_uop[0].itype == ITYPE_FENCE_I));
  assign cover_plain = (|spec.io_fence_order) && normal && commit_uop[0].itype == ITYPE_FENCE;
  assign cover_insn = spec.io_fence_instruction && bcast_fence_i;
  assign cover_sfence = spec.io_fence_translation && bcast_fence;
  assign cover_interrupt = bcast_interrupt && committed_store_pending && retired_fence[0];
endmodule
""")
sources = [rtl / 'common' / f'{name}.sv'
           for name in ('ttg_cfg_pkg', 'ttg_onehot_mux', 'ttg_first_set')]
sources += [rtl / 'backend/idu/idu_ctrl_decode.sv', rob / 'pkg/rob_pkg.sv']
sources += [rob / f'rob_{name}.sv' for name in ('entry', 'wb_decode', 'trap_ctrl', 'core_cpt')]
d = yosys.Design()
for command in (
    'read_slang -DSYNTHESIS -DTTG_EBREAK_TRAP -Wno-unconnected-output-port --top FenceSAT '
    + ' '.join(map(str, [*sources, ref, top])),
    'hierarchy -top FenceSAT', 'cutpoint t:$dff* t:$sdff* t:$adff*', 'opt -fast', 'check -assert',
    'sat -prove decode_ok 1 -prove retire_ok 1 -verify -timeout 60',
    *(f'sat -prove {name} 0 -falsify -timeout 60 -show {name} -show inst -show mode -show tvm' for name in
      ('cover_plain','cover_insn','cover_sfence','cover_interrupt','reserved_decode',
       'user_sfence','tvm_sfence'))
):
    yosys.run_pass(command, d)
