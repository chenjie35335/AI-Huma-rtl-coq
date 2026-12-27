#!/usr/bin/env python3
"""Actual RV32 mul_core compared to RiscvTrans and a Python integer oracle."""
from pathlib import Path
from subprocess import run
import os
import random
import re

os.chdir(Path(__file__).resolve().parents[1])
ref = Path('verification/reference/CheckerWithAction.sv')
work = Path('build/mul')
work.mkdir(parents=True, exist_ok=True)
header = ref.read_text().split('module RiscvTrans(')[1].split(');')[0]
ports = re.findall(r'^  input\s+(?:\[[^\]]+\]\s*)?(\w+)', header, re.M)
pins = dict(io_valid="1'b1", io_now_pc="32'h80000000", io_now_privilege_mode="2'd3",
            io_now_privilege_csr_misa="32'h40141100", io_fetch_0_data='inst[15:0]',
            io_fetch_1_data='inst[31:16]', io_now_reg_1='a', io_now_reg_2='b')
assert len(ports) == header.count('input ') and set(pins) <= set(ports)
zero = "'0"
connections = ',\n'.join(f'.{p}({pins.get(p, zero)})' for p in ports)
edge = [0, 1, 2, 3, 0x7fffffff, 0x80000000, 0x80000001, 0xfffffffe, 0xffffffff,
        0x00010000, 0x55555555, 0xaaaaaaaa]
rng = random.Random(0x52563332)
pairs = [(x, y) for x in edge for y in edge]
pairs.extend((rng.getrandbits(32), rng.getrandbits(32)) for _ in range(1024))
with (work / 'vectors.hex').open('w') as f:
    for op in range(4):
        for a, b in pairs:
            x = a - (1 << 32) if op in (1, 2) and a >> 31 else a
            y = b - (1 << 32) if op == 1 and b >> 31 else b
            v = (x * y >> (32 if op else 0)) & 0xffffffff
            print(f'{op:x}{a:08x}{b:08x}{v:08x}', file=f)
tb = work / 'mul_test.sv'
tb.write_text(f"""
module mul_test;
  localparam int N = {4 * len(pairs)};
  logic [99:0] vectors [N];
  logic [1:0] op;
  logic [31:0] a,b,want;
  wire [31:0] got;
  wire [31:0] inst = {{7'h1, 5'd2, 5'd1, 1'b0, op, 5'd3, 7'h33}};
  mul_core dut(.func3(op), .is_word(1'b0), .src1_rdata(a), .src2_rdata(b), .result(got));
  RiscvTrans spec({connections});
  initial begin
    $readmemh("build/mul/vectors.hex", vectors);
    for (int i=0; i<N; i++) begin
      {{op,a,b,want}} = vectors[i][97:0];
      #1;
      if (got !== want || spec.io_commit_exception || spec.io_commit_rdData !== want ||
          spec.io_next_reg_3 !== want || spec.io_commit_rdAddr !== 3 ||
          !spec.io_commit_readRs1 || !spec.io_commit_readRs2 ||
          spec.io_commit_rs1Addr !== 1 || spec.io_commit_rs2Addr !== 2 ||
          spec.io_next_pc !== 32'h80000004 || spec.io_mem_write_valid || spec.io_mem_read_valid)
        $fatal(1,"op=%0d a=%h b=%h got=%h ref=%h expected=%h", op,a,b,got,spec.io_commit_rdData,want);
    end
    $display("PASS %0d RV32 M multiplication vectors", N);
    $finish;
  end
endmodule
""")
rtl = Path('build/rv32/rtl')
run(['verilator', '--binary', '--timing', '--top-module', 'mul_test', '-j', '8',
     '-Wno-PINMISSING', '-Wno-WIDTHEXPAND', '-DSYNTHESIS', '--Mdir', work / 'obj',
     rtl / 'common/ttg_cfg_pkg.sv', rtl / 'backend/exu_fu/mul_core.sv', ref, tb], check=True)
run([work / 'obj/Vmul_test'], check=True)
