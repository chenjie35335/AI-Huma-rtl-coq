#!/usr/bin/env python3
"""Two-state SAT for RV32 lp_ptr P1, the observer, and bare M-mode stores.

Each observed STQ payload is arbitrary. Since the payload comparison reads
one entry at a time, broadcast a single symbolic payload to all entries.
The pointer and write-back vector remain independent of that payload.
The test does not prove the reachability of an arbitrary input or the
operand/translation relation between dispatch and commit.
"""
from pathlib import Path
import os
import re
import sys

os.chdir(Path(__file__).resolve().parents[1])
sys.path.insert(0, 'build/huma_deps')
from pyosys import libyosys as yosys

rtl = Path('build/rv32/rtl')
lsu = rtl / 'backend/lsu'
ref = Path('verification/reference/CheckerWithAction.sv')
header = ref.read_text().split('module RiscvTrans(')[1].split(');')[0]
ports = re.findall(r'^  input\s+(?:\[[^\]]+\]\s*)?(\w+)', header, re.M)
pins = dict(io_valid="1'b1", io_now_pc="32'h80001000", io_now_privilege_mode="2'd3",
            io_fetch_0_data="inst[15:0]", io_fetch_1_data="inst[31:16]")
for k in range(1, 32):
    pins[f'io_now_reg_{k}'] = f"rs1 == 5'd{k} ? x : (rs2 == 5'd{k} ? y : 32'd0)"
assert set(pins) <= set(ports)
connections = ',\n'.join(f'.{p}({pins.get(p, "0")})' for p in ports)
out = Path('build/huma-store-sat.sv')
out.write_text("""module StoreSAT
  import ttg_cfg_pkg::*;
  import lp_pkg::*;
(
  input logic clk, rst_n, rob_bcast_flush,
  input logic [NCM-1:0] retire,
  input logic [4:0] typ [NCM], amo [NCM],
  input logic [SQW-1:0] rob_commit_commit_entry_uop_stq_idx [NCM],
  input logic [SQ-1:0] wb,
  input logic suppressed, lrsc, sc_pass,
  input logic [31:0] x, y, queued_data,
  input logic [4:0] rs1, rs2,
  input logic [11:0] imm,
  input logic [2:0] f, sq_func,
  output logic p1_ok, payload_ok, lanes_ok, cover_sb, cover_sh, cover_sw, cover_alias
);
  wire [31:0] inst = {imm[11:5],rs2,rs1,f,imm[4:0],7'h23};
  RiscvTrans spec(
""" + connections + """
  );
  wire [31:0] base = rs1==0 ? 0 : x;
  wire [31:0] data = rs2==0 ? 0 : rs2==rs1 ? x : y;
  wire [31:0] addr = base + {{20{imm[11]}},imm};
  wire [NCM-1:0] rob_commit_commit_entry_uop_rob_flag = '0;
  wire [ROBW-1:0] rob_commit_commit_entry_uop_rob_idx [NCM] = '{default:'0};
  wire [BRW-1:0] br_al [SQ] = '{default:'0};
  wire [SQW-1:0] head;
  wire [CNTW-1:0] committed;
  if (1) begin : u_back
    if (1) begin : u_lsu
      if (1) begin : g_pipe
        if (1) begin : u_pipe
          if (1) begin : u_core
            wire [SQ-1:0] alive_w;
            lp_stq_t sq[SQ];
            for (genvar j=0;j<SQ;j++) begin : init_sq
              assign sq[j]='{data:queued_data,paddr:addr,vaddr:addr,func3:sq_func,
                  suppress:suppressed,lrsc:lrsc,sc_pass:sc_pass,default:'0};
            end
            lp_ptr u_ptr (.clk, .rst_n, .flush(rob_bcast_flush), .mispred('0),
              .dec_br_mask('0), .cm_valid(retire), .cm_type(typ), .cm_amo_op(amo),
              .cm_stq_idx(rob_commit_commit_entry_uop_stq_idx), .wbd_vec(wb),
              .al_req('0), .br_al, .done_vec('0), .done_q_vec('0), .alive_w,
              .head_q(head), .ccount_q(committed));
          end
        end
      end
    end
  end
  `include "huma_store.svh"
  // Serial scan independent of the DUT parallel prefix.
  logic [SQW-1:0] cursor;
  logic prefix;
  logic [NCM-1:0] enable;
  always_comb begin
    cursor=head+committed[SQW-1:0];
    prefix=1;
    enable=0;
    for (int k=0;k<NCM;k++) begin
      if (retire[k] && (typ[k]==6 || (typ[k]==18 && amo[k]!=2))) begin
        prefix = prefix && cursor==rob_commit_commit_entry_uop_stq_idx[k] &&
                 wb[rob_commit_commit_entry_uop_stq_idx[k]];
        enable[k] = prefix && !rob_bcast_flush && !suppressed && (!lrsc || sc_pass);
        cursor=cursor+1;
      end
    end
  end
  assign p1_ok = huma_store_valid == enable;
  wire aligned = f==0 || (f==1 && !addr[0]) || (f==2 && !addr[1:0]);
  wire [5:0] bits = 6'd8 << f;
  wire [4:0] strobe = ((5'd1 << (bits/8))-1) << addr[1:0];
  wire [31:0] mask = (32'd1 << bits)-1;
  wire [NCM-1:0] correct, lanes;
  for (genvar i=0;i<NCM;i++) begin : check
    assign correct[i] = huma_store_addr[i]==spec.io_mem_write_addr &&
      huma_store_width[i]==spec.io_mem_write_memWidth &&
      huma_store_width[i]==bits && huma_store_mask[i]==mask &&
      ((((huma_store_data[i] ^ spec.io_mem_write_data) & mask)==0) ==
        (((queued_data ^ data) & mask)==0)) &&
      huma_store_full_strb[i]==strobe &&
      huma_store_aligned_data[i]==((queued_data & mask) << {addr[1:0],3'b000});
    // Independent STQ function makes the two 32-bit width encodings
    // distinguishable. Check the actual package functions on every lane.
    assign lanes[i] = huma_store_width[i]!=bits ||
      (((huma_store_strb[i]==strobe[3:0]) &&
        (((huma_store_aligned_data[i] >> {addr[1:0],3'b000}) & mask)==(queued_data & mask)))
        == (sq_func[1:0]!=3));
  end
  wire matching = aligned && sq_func[1:0]==f[1:0];
  assign payload_ok = !matching || (spec.io_mem_write_valid && !spec.io_commit_exception && (&correct));
  assign lanes_ok = !aligned || (&lanes);
  wire differ_high = queued_data!=data && ((queued_data ^ data) & mask)==0;
  assign cover_sb = matching && f==0 && (&huma_store_valid) && differ_high;
  assign cover_sh = matching && f==1 && (&huma_store_valid) && differ_high;
  assign cover_sw = matching && f==2 && (&huma_store_valid);
  assign cover_alias = aligned && f==2 && sq_func==3 && (&huma_store_valid) &&
    huma_store_width[0]==32 && huma_store_strb[0]==0;
endmodule
""")
sources = [rtl / 'common' / f'{n}.sv' for n in ('ttg_cfg_pkg','ttg_onehot_to_idx','ttg_first_set')]
sources += [lsu / f'{n}.sv' for n in ('lsu_pkg','lp_pkg','lp_ffs','lp_ptr')] + [ref, out]
d = yosys.Design()
for cmd in (
    'read_slang -DSYNTHESIS -Wno-unconnected-output-port -Iverification/rtl --top StoreSAT ' +
        ' '.join(map(str, sources)),
    'hierarchy -top StoreSAT', 'opt -fast', 'check -assert',
    *(f'sat -seq 1 -prove cover_{c} 0 -falsify -timeout 60' for c in ('sb','sh','sw','alias')),
    'sat -seq 1 -prove lanes_ok 1 -verify -timeout 90',
    'sat -seq 1 -prove p1_ok 1 -verify -timeout 90',
    'sat -seq 1 -prove payload_ok 1 -verify -timeout 90'
):
    yosys.run_pass(cmd, d)
