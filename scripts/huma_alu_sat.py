#!/usr/bin/env python3
"""Check RV32I ALU decode, dispatch, execution and GPR effect against RiscvTrans.

Each worker specializes only the encoding bits fixed by the ISA.  Remaining
fields, all 31 writable GPRs, word-aligned PC and mode (M/S/U) are free.
The combinational boundary supplies architectural sources to execution and
checks the corresponding single-instruction effect. For comparisons, shifts, SUB, XOR and AND it
also permits arbitrary replacement data when the result cancels. Rename and retirement
history, fetch faults, virtual translation and asynchronous events are outside.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import re
import subprocess
import sys

os.chdir(Path(__file__).resolve().parents[1])
rtl = Path('build/rv32/rtl')
ref = Path('verification/reference/CheckerWithAction.sv')
out_dir = Path('build/huma-alu-proof')

# funct3 order; SUB/SRA and SRAI use funct7=0x20.
R = ('ADD', 'SLL', 'SLT', 'SLTU', 'XOR', 'SRL', 'OR', 'AND', 'SUB', 'SRA')
I = ('ADDI', 'SLLI', 'SLTI', 'SLTIU', 'XORI', 'SRLI', 'ORI', 'ANDI', 'SRAI')
OPS = R + I + ('LUI', 'AUIPC')


def encoding(op):
    if op in R:
        f3 = {'SUB': 0, 'SRA': 5}.get(op, R.index(op))
        f7 = 32 if op in ('SUB', 'SRA') else 0
        return f"{{7'd{f7}, payload[24:15], 3'd{f3}, payload[11:7], 7'h33}}"
    if op in I:
        f3 = 5 if op == 'SRAI' else I.index(op)
        hi = ("7'd32" if op == 'SRAI' else "7'd0") if f3 in (1, 5) else 'payload[31:25]'
        return f"{{{hi}, payload[24:15], 3'd{f3}, payload[11:7], 7'h13}}"
    return {'LUI': "{payload, 7'h37}", 'AUIPC': "{payload, 7'h17}"}[op]


def miter(op):
    header = ref.read_text().split('module RiscvTrans(')[1].split(');')[0]
    ports = re.findall(r'^  input\s+(?:\[[^\]]+\]\s*)?(\w+)', header, re.M)
    pins = dict(io_valid="1'b1", io_now_pc="pc", io_now_privilege_mode="priv",
                io_fetch_0_data="inst[15:0]", io_fetch_1_data="inst[31:16]")
    for k in range(1, 32):
        pins[f'io_now_reg_{k}'] = f'bank[{k}]'
    assert set(pins) <= set(ports)
    connections = ',\n'.join(f'.{p}({pins.get(p, "0")})' for p in ports)
    rows = '\n'.join(
        f'  assign same[{k}] = spec.io_next_reg_{k} == '
        f"(de ? (dest == 6'd{k} ? result : bank[{k}]) : bank[{k}]);" for k in range(32))
    # Leave the original execution path selectable for every input.
    if op in ('SUB', 'XOR', 'SLT', 'SLTU'):
        lhs = rhs = '(replace_data && a == b ? alternate : {})'
        if op == 'SLTU':
            lhs = '(replace_data && (a == b || b == 0) ? alternate : {})'
    elif op in ('SLL', 'SRL', 'SRA'):
        lhs = '{}'
        rhs = '(replace_data && a == 0 ? alternate : {})'
    elif op in ('ANDI', 'ORI', 'SLTIU'):
        mask = "12'hfff" if op == 'ORI' else "12'd0"
        lhs = '(replace_data && inst[31:20] == ' + mask + ' ? alternate : {})'
        rhs = '{}'
    elif op == 'AND':
        lhs = '(replace_data && b == 0 ? alternate : {})'
        rhs = '(replace_data && a == 0 && b != 0 ? alternate : {})'
    else:
        lhs = rhs = '{}'
    return """module AluSAT import ttg_cfg_pkg::*; import dis_pkg::*; (
  input logic [29:0] pc_word, input logic [31:7] payload,
  input logic [31:1][31:0] old, input logic [1:0] mode,
  input logic allow_elim, replace_data, input logic [31:0] alternate,
  output logic [31:0] inst, pc, result, spec_data, same, a, b,
  output logic [1:0] priv,
  output logic ok, src_ok, route_ok, commit_ok, nonzero_rd, zero_rd,
               zero_src, zero_src2, shared_src, elim, issued_move, active, changed, changed_zero_rhs
);
  assign pc = {pc_word, 2'b00};
  assign priv = mode == 2 ? 2'd3 : mode;
  assign inst = """ + encoding(op) + """;
  wire [4:0] rs1 = inst[19:15], rs2 = inst[24:20], rd = inst[11:7];
  wire [31:0][31:0] bank = {old,32'd0};
  RiscvTrans spec(
""" + connections + """
  );
  wire [4:0] ty;
  wire [5:0] r1, r2, dest;
  wire de, illegal, s1, s2, s1pc, s2imm, word_op, fp, fp1, fp2;
  wire [2:0] func3;
  wire [6:0] func7;
  wire [31:0] imm;
  idu_decoder dec(.entry_valid(1'b1), .entry_inst(inst), .entry_page_fault_inst('0),
    .entry_ftq_idx('0), .entry_ftq_offset('0), .entry_ftq_is_last('0),
    .uop_src1_areg(r1), .uop_src2_areg(r2), .uop_dest_areg(dest), .uop_dest_en(de),
    .uop_src1_en(s1), .uop_src2_en(s2), .uop_src1_is_pc(s1pc), .uop_src2_is_imm(s2imm),
    .uop_dest_fp(fp), .uop_src1_fp(fp1), .uop_src2_fp(fp2),
    .uop_is_word(word_op), .uop_func3(func3), .uop_func7(func7), .uop_imm(imm),
    .uop_type(ty), .uop_illegal_inst(illegal));

  // The reference count and bypass checks can only veto an eligible move.
  // Explore both dispatch outcomes with the actual rename eligibility function.
  wire move_shape = ren_pkg::ren_is_move_shape(ty,s2imm,word_op,func3,imm,s1,s1pc,r1,de,dest);
  assign elim = MOVE_ELIM != 0 && allow_elim && move_shape;
  dis_iss_uop_t base, uops[IQ_NUM];
  wire [IQ_NUM-1:0] has;
  wire [CPLT_MASK_W-1:0] expected;
  assign base = '{src1_en:s1, src2_en:s2, src1_is_pc:s1pc, src2_is_imm:s2imm,
                 func3:func3, func7:func7, imm:imm, is_word:word_op, dest_en:de,
                 op:UOP_ADD, default:'0};
  dispatch_decompose split(.base, .itype(inst_type_e'(ty)),
    .cls(dis_classify(inst_type_e'(ty),func7[6:2],0)),
    .is_rvc('0), .fp_cls('0), .me_elim(elim), .has_iq(has), .uop_iq(uops),
    .expect_mask(expected));
  // Ascending equality muxes represent arbitrary bank reads.  They share
  // logic with the reference after synthesis and force x0 to zero.
  always_comb begin
    a = 0;
    b = 0;
    for (int k = 1; k < 32; k++) begin
      if (s1 && r1 == 6'(k)) a = bank[k];
      if (s2 && r2 == 6'(k)) b = bank[k];
    end
  end
  wire [31:0] issued_a = """ + lhs.format('a') + """;
  wire [31:0] issued_b = """ + rhs.format('b') + """;
  wire [31:0] arithmetic;
  wire complete, ready;
  alu execute(.en(has[IQ_INT]), .consume(1'b1), .op(uops[IQ_INT].op),
    .func3(uops[IQ_INT].func3), .func7(uops[IQ_INT].func7),
    .src1_is_pc(uops[IQ_INT].src1_is_pc), .src2_is_imm(uops[IQ_INT].src2_is_imm),
    .is_word(uops[IQ_INT].is_word), .pc, .imm(uops[IQ_INT].imm),
    .src1_rdata(issued_a), .src2_rdata(issued_b), .result(arithmetic), .complete, .ready);
  assign result = elim ? a : arithmetic;
  assign spec_data = spec.io_commit_rdData;
  wire op_r = inst[6:0] == 7'h33;
  wire op_i = inst[6:0] == 7'h13;
  assign src_ok = spec.io_commit_readRs1 == (op_r || op_i) &&
                  spec.io_commit_readRs2 == op_r &&
                  (!spec.io_commit_readRs1 ||
                   (s1 && r1 == rs1 && spec.io_commit_rs1Addr == rs1)) &&
                  (!spec.io_commit_readRs2 ||
                   (s2 && r2 == rs2 && spec.io_commit_rs2Addr == rs2)) &&
                  (!s1 || !r1[5]) && (!s2 || !r2[5]) &&
                  (!s1 || r1 != 0 || a == 0) && (!s2 || r2 != 0 || b == 0) &&
                  (!s1 || !s2 || r1 != r2 || a == b);
  assign route_ok = ty == INST_ADD && !illegal && !fp && !fp1 && !fp2 && !word_op &&
        ready && (elim ? (has == 0 && !complete && expected == 0 && de && r1 != 0) :
         (has == 1 && complete && expected == CPLT_G0 &&
          uops[IQ_INT].op == UOP_ADD && uops[IQ_INT].dest_en == de &&
          uops[IQ_INT].src1_en == s1 && uops[IQ_INT].src2_en == s2));
  assign active = !spec.io_commit_exception && spec.io_fetchValid;
  assign commit_ok = active && dest == rd && de == (rd != 0) &&
                     spec.io_commit_rdAddr == rd && (!de || result == spec_data) &&
                     spec.io_next_pc == pc + 32'd4 && spec.io_next_privilege_mode == priv &&
                     !spec.io_mem_write_valid && !spec.io_mem_read_valid;
""" + rows + """
  assign ok = route_ok && src_ok && commit_ok && (&same);
  assign changed = active && de && complete && (issued_a != a || issued_b != b);
  assign changed_zero_rhs = changed && a != 0 && b == 0 && issued_b == 0;
  assign nonzero_rd = active && de && result != 0;
  assign zero_rd = active && rd == 0;
  assign zero_src = active && de && s1 && r1 == 0;
  assign zero_src2 = active && de && s2 && r2 == 0 && a != 0;
  assign issued_move = move_shape && complete && a != 0;
  assign shared_src = active && de && s1 && s2 && r1 == r2 && r1 != 0 && a != 0;
endmodule
"""


def witnesses(op):
    covers = ['nonzero_rd', 'zero_rd']
    if op in I + R:
        covers.append('zero_src')
    if op in R:
        covers.extend(['zero_src2', 'shared_src'])
    if op in ('SUB', 'XOR', 'AND', 'SLT', 'SLTU', 'SLL', 'SRL', 'SRA', 'ANDI', 'ORI', 'SLTIU'):
        covers.append('changed')
    if op == 'SLTU':
        covers.append('changed_zero_rhs')
    if op == 'ADDI':
        covers.extend(['elim', 'issued_move'])
    return covers


def check(op):
    sys.path.insert(0, 'build/huma_deps')
    from pyosys import libyosys as yosys
    src = out_dir / f'{op}.sv'
    src.write_text(miter(op))
    files = [rtl/'common'/f'ttg_{m}.sv' for m in
             ('cfg_pkg', 'first_set', 'onehot_mux', 'onehot_to_idx', 'popcount')]
    for sub, modules in [('idu', 'idu_ctrl_decode idu_imm_gen idu_decoder'),
                         ('ren', 'ren_pkg'), ('dispatch', 'dis_pkg dispatch_decompose'),
                         ('exu_fu', 'exu_fu_pkg exu_fu_sc_ctl alu_shift alu_decode alu_clmul alu_bitcnt alu')]:
        files.extend(rtl/'backend'/sub/f'{m}.sv' for m in modules.split())
    design = yosys.Design()
    for cmd in ('read_slang -DSYNTHESIS -Wno-unconnected-output-port --top AluSAT ' +
                ' '.join(map(str, files + [ref, src])),
                'hierarchy -top AluSAT', 'opt -full', 'techmap', 'opt -fast', 'abc -g simple', 'opt_clean', 'check -assert',
                'sat -verify -prove ok 1 -show-outputs -timeout 90',
                *(f'sat -set {c} 1 -show inst -show priv -show a -show b -show result -show {c} -timeout 30'
                  for c in witnesses(op))):
        yosys.run_pass(cmd, design)


def launch(op):
    log = out_dir / f'{op}.log'
    with log.open('w') as stream:
        ret = subprocess.run([sys.executable, __file__, '--worker', op],
                             stdout=stream, stderr=subprocess.STDOUT)
    text = log.read_text()
    if ret.returncode or 'SAT proof finished - no model found: SUCCESS!' not in text:
        print(f'{op}: failed, see {log}', flush=True)
        return False
    count = text.count('SAT solving finished - model found:')
    if count != len(witnesses(op)):
        print(f'{op}: incomplete witness set in {log}', flush=True)
        return False
    print(f'{op}: proved, {count} SAT witnesses', flush=True)
    return True


if __name__ == '__main__':
    out_dir.mkdir(parents=True, exist_ok=True)
    if sys.argv[1:2] == ['--worker']:
        check(sys.argv[2])
    else:
        selected = sys.argv[1:] or OPS
        if not set(selected) <= set(OPS):
            raise SystemExit('Expected RV32I mnemonics: ' + ' '.join(OPS))
        with ThreadPoolExecutor(max_workers=int(os.getenv('JOBS', '8'))) as pool:
            good = list(pool.map(launch, selected))
        if not all(good):
            raise SystemExit(1)
