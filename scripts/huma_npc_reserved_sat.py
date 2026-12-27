#!/usr/bin/env python3
"""Compare reserved BRANCH and JALR decoding with the generated RiscvTrans.

Run from the project root after extracting the pinned RV32 RTL. Bare mode,
no pending interrupts or instruction-fetch faults, PC 0x80001000.
The proof ranges over all non-reserved privilege modes and all other bits
of the instruction. It concerns the IDU's combinational decode only.
"""
import sys
from tempfile import TemporaryDirectory
from pathlib import Path

sys.path.insert(0, "build/huma_deps")
from pyosys import libyosys as yosys
import re
rtl = Path('build/rv32/rtl')
ref = Path('verification/reference/CheckerWithAction.sv')
header = ref.read_text().split('module RiscvTrans(')[1].split(');')[0]
ports = re.findall(r'^  input\s+(?:\[[^\]]+\]\s*)?(\w+)', header, re.M)
pins = dict(io_valid="1'b1", io_now_pc="32'h80001000", io_now_privilege_mode="mode",
            io_fetch_0_data="inst[15:0]", io_fetch_1_data="inst[31:16]")
assert set(pins) <= set(ports)
connections = ',\n'.join(f'.{p}({pins.get(p, "0")})' for p in ports)
tmp = TemporaryDirectory(prefix='npc-reserved-',dir='build')
top = Path(tmp.name) / 'Illegal.sv'
top.write_text("""module IllegalSAT (input logic [31:0] inst,input logic [1:0] mode,output logic mismatch, ok, illegal, exception, output logic [4:0] kind);
  idu_ctrl_decode dut (.inst, .uop_type(kind), .illegal_inst(illegal));
  RiscvTrans spec(""" + connections + """);
  wire br = inst[6:0] == 99 && (inst[14:12]==2 || inst[14:12]==3);
  wire jr = inst[6:0] == 103 && inst[14:12]!=0;
  assign exception = spec.io_commit_exception;
  assign mismatch = !illegal && ((br && kind==4)||(jr && kind==2)) && exception &&
         (mode==3 ? spec.io_next_privilege_csr_mcause==2 : 1);
  assign ok = mode == 2 || !(br||jr) || mismatch;
endmodule
""")
src = [rtl / 'common' / f'{name}.sv' for name in ('ttg_cfg_pkg','ttg_onehot_mux','ttg_first_set')]
src += [rtl / 'backend/idu/idu_ctrl_decode.sv',ref,top]
d = yosys.Design()
for command in (
    'read_slang -DSYNTHESIS -DTTG_EBREAK_TRAP -Wno-unconnected-output-port --top IllegalSAT ' + ' '.join(map(str, src)),
    'hierarchy -top IllegalSAT','opt -fast','check -assert',
    'sat -prove ok 1 -verify -timeout 60 -show inst -show mode -show illegal -show exception -show kind',
    *(f'sat -prove mismatch 1 -set mode 3 -set inst {i} -verify -timeout 60'
      for i in [0x1067, 0x2063, 0x3063])):
    yosys.run_pass(command,d)
tmp.cleanup()
print('All reserved BRANCH and JALR encoding checks passed.')
print('M-mode cases 0x00001067, 0x00002063, 0x00003063 have IDU illegal=0, reference exception=1 with mcause=2.')
