#!/usr/bin/env python3
"""RV32 control-flow arithmetic versus the emitted RiscvTrans (pyosys).
Use the DUT decoder, dispatch decomposition, BRU and link ALU with the
same PC. Allow arbitrary branch inputs preserving the comparison bit. This combinational
check does not assume or prove the ROB/rename history. Bare M-mode, no IRQ,
no C extension. Drive the ROB trap controller with a non-page-faulting
decoded branch at the head. The remaining ROB fields and single_commit are free.
"""
import os
from pathlib import Path
import re
import sys

os.chdir(Path(__file__).resolve().parents[1])
sys.path.insert(0, 'build/huma_deps')
from pyosys import libyosys as yosys

rtl = Path('build/rv32/rtl')
ref = Path('verification/reference/CheckerWithAction.sv')
header = ref.read_text().split('module RiscvTrans(')[1].split(');')[0]
ports = re.findall(r'^  input\s+(?:\[[^\]]+\]\s*)?(\w+)', header, re.M)
pins = dict(io_valid="1'b1", io_now_pc="pc", io_now_privilege_mode="2'd3",
            io_fetch_0_data="inst[15:0]", io_fetch_1_data="inst[31:16]")
for k in range(1, 32):
    pins[f'io_now_reg_{k}'] = f"rs1 == 5'd{k} ? x : (rs2 == 5'd{k} ? y : 32'd0)"
assert set(pins) <= set(ports)
connections = ',\n'.join(f'.{p}({pins.get(p, "0")})' for p in ports)
out = Path('build/huma-pc-sat.sv')
out.write_text("""module PcSAT import ttg_cfg_pkg::*; import dis_pkg::*; (
  input logic [29:0] pc_word, input logic [31:0] x, y, alt_a, alt_b, input logic replace_data,
  input logic [31:7] payload, input logic [2:0] kind,
  input rob_pkg::rob_entry_t prior, input logic single_commit,
  output logic ok, changed, aligned, misaligned, taken,
  output logic [31:0] inst, pc, npc, spec_npc, link, spec_link
);
  assign pc = {pc_word, 2'b00};
  wire branch = kind < 6;
  wire [2:0] f3 = kind < 2 ? kind : kind + 3'd2;
  assign inst = branch ? {payload[31:15],f3,payload[11:7],7'h63} :
                kind == 6 ? {payload,7'h6f} : {payload[31:15],3'd0,payload[11:7],7'h67};
  wire [4:0] rs1 = inst[19:15], rs2 = inst[24:20];
  RiscvTrans spec(
""" + connections + """
  );
  assign spec_npc = spec.io_next_pc;
  assign spec_link = spec.io_commit_rdData;
  wire [4:0] ty;
  wire [5:0] r1, r2, dest;
  wire de, illegal, s1, s2, s1pc, s2imm, word_op;
  wire [2:0] func3;
  wire [6:0] func7;
  wire [31:0] imm;
  idu_decoder dec(.entry_valid(1'b1), .entry_inst(inst), .entry_page_fault_inst('0),
    .entry_ftq_idx('0), .entry_ftq_offset('0), .entry_ftq_is_last('0),
    .uop_src1_areg(r1), .uop_src2_areg(r2), .uop_dest_areg(dest), .uop_dest_en(de),
    .uop_src1_en(s1), .uop_src2_en(s2), .uop_src1_is_pc(s1pc), .uop_src2_is_imm(s2imm),
    .uop_is_word(word_op), .uop_func3(func3), .uop_func7(func7), .uop_imm(imm),
    .uop_type(ty), .uop_illegal_inst(illegal));
  wire [31:0] a = rs1 == 0 ? 0 : x;
  wire [31:0] b = rs2 == 0 ? 0 : rs1 == rs2 ? x : y;
  dis_iss_uop_t base, uops[IQ_NUM];
  wire [IQ_NUM-1:0] has;
  assign base = '{src1_en:s1, src2_en:s2, src1_is_pc:s1pc, src2_is_imm:s2imm,
                 func3:func3, func7:func7, imm:imm, is_word:word_op, dest_en:de,
                 op:UOP_ADD, default:'0};
  dispatch_decompose split(.base, .itype(inst_type_e'(ty)),
    .cls(dis_classify(inst_type_e'(ty),func7[6:2],0)),
    .is_rvc('0), .fp_cls('0), .me_elim('0), .has_iq(has), .uop_iq(uops));
  function automatic logic cmp(input logic [2:0] f, input logic [31:0] u, v);
    if (f < 2) return u == v;
    if (f < 6) return $signed(u) < $signed(v);
    return u < v;
  endfunction
  wire replace_pair = branch && replace_data && cmp(f3,a,b) == cmp(f3,alt_a,alt_b);
  wire [31:0] issued_a = replace_pair ? alt_a : a;
  wire [31:0] issued_b = replace_pair ? alt_b : b;
  assign changed = issued_a != a && issued_b != b && aligned;
  bru br(.en(has[IQ_BR]), .consume(1'b1), .op(uops[IQ_BR].op),
    .func3(uops[IQ_BR].func3), .src1_en(uops[IQ_BR].src1_en),
    .src1_rdata(issued_a), .src2_rdata(issued_b), .pc, .imm(uops[IQ_BR].imm),
    .ftq_pred_taken('0), .ftq_is_rvc('0), .ftq_next_pc('0), .br_taken(taken), .diag_val(npc));
  alu adder(.en(has[IQ_INT]), .consume(1'b1), .op(uops[IQ_INT].op),
    .func3(uops[IQ_INT].func3), .func7(uops[IQ_INT].func7),
    .src1_is_pc(uops[IQ_INT].src1_is_pc), .src2_is_imm(uops[IQ_INT].src2_is_imm),
    .is_word(uops[IQ_INT].is_word), .pc, .imm(uops[IQ_INT].imm),
    .src1_rdata(a), .src2_rdata(b), .result(link));
  assign aligned = npc[1:0] == 0;
  assign misaligned = npc[1:0] == 2;
  rob_pkg::rob_entry_t head;
  always_comb begin
    head = prior;
    head.itype = ty;
    head.diag_val = npc;
    head.illegal_inst = illegal;
    head.pf_inst = 0;
    head.pf_load = 0;
    head.pf_store = 0;
  end
  wire rob_exception, rob_flush, rob_tval;
  rob_trap_ctrl traps(.single_commit, .interrupt_fire(1'b0), .single_uop(head),
    .ftq_resp_pc(pc), .flush(rob_flush), .exception(rob_exception), .trap_val_valid(rob_tval));
  wire src_ok = (!s1 || r1 == rs1) && (!s2 || r2 == rs2);
  wire wb_ok = branch ? (!de && spec.io_commit_rdAddr == 0) :
    (has[IQ_INT] && link == pc+4 && spec.io_commit_rdAddr == inst[11:7] &&
     (inst[11:7] == 0 || (de && dest == inst[11:7] && link == spec_link)));
  assign ok = !illegal && has[IQ_BR] && src_ok && !npc[0] &&
    !rob_exception && (rob_flush == (single_commit && head.flush_pipe)) && !rob_tval &&
    (aligned ? (!spec.io_commit_exception && npc == spec_npc && wb_ok) :
               (taken && spec.io_commit_exception && spec.io_next_privilege_csr_mcause == 0 &&
                spec.io_next_privilege_csr_mtval == npc));
endmodule
""")
files = [rtl/'common'/f'ttg_{m}.sv' for m in
         ('cfg_pkg','first_set','onehot_mux','onehot_to_idx','popcount')]
for sub, modules in [('rob', 'pkg/rob_pkg rob_trap_ctrl'),
                     ('idu', 'idu_ctrl_decode idu_imm_gen idu_decoder'),
                     ('dispatch', 'dis_pkg dispatch_decompose'),
                     ('exu_fu', 'exu_fu_pkg exu_fu_sc_ctl alu_shift alu_decode alu_clmul alu_bitcnt alu bru')]:
    files.extend(rtl/'backend'/sub/f'{m}.sv' for m in modules.split())
design = yosys.Design()
for cmd in ('read_slang -DSYNTHESIS -DTTG_EBREAK_TRAP -Wno-unconnected-output-port --top PcSAT ' +
            ' '.join(map(str, files + [ref, out])),
            'hierarchy -top PcSAT', 'opt -fast', 'check -assert',
            'sat -verify -prove ok 1 -show-ports -timeout 120',
            *(f'sat -set single_commit 1 -set kind {k} -prove {signal} 0 -falsify -timeout 30'
              for k in range(8) for signal in ('aligned','misaligned')),
            *(f'sat -set single_commit 1 -set kind {k} -prove changed 0 -falsify -timeout 30'
              for k in range(6))):
    yosys.run_pass(cmd, design)
