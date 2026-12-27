#!/usr/bin/env python3
"""Two-cycle checks across actual RV32 LSU L1, PL12 registers and L2."""
from pathlib import Path
import subprocess
from huma_smt_comb import yosys

subprocess.run(["bash", "scripts/huma_rv32.sh"], check=True)
rtl = Path("build/rv32/rtl")
lsu = rtl / "backend/lsu"
out = Path("build/huma-l1-smt")
out.mkdir(parents=True, exist_ok=True)
src = out / "Launch.sv"
first = (lsu/"lp_l1.sv").read_text().split("module lp_l1", 1)[1].split("output logic", 1)[0]
extra = (lsu/"lp_l1b.sv").read_text().split("ld_retry_busy,", 1)[1].split("output logic", 1)[0]
src.write_text("module Launch"+first+"""
 input logic clk, input logic [NLD-1:0] ld_retry_busy,
 input logic [SQ-1:0] alive_w,
"""+extra+"""
 output logic consistent, duplicate, conflict, pageForward);
 lp_l1in_t l1 [NLD];
 logic [1:0] l_tlb [NLD];
 logic l_hit [NLD], l_mmio [NLD];
 logic [31:0] l_paddr [NLD], dcl_req_addr [NLD];
 logic [30:0] dcl_req_id_o [NLD];
 logic [NLD-1:0] dcl_req_valid;
 lp_pl12_t pl12_q [NLD];
 lp_l2dec_t dec [NLD];
 lp_l1 a(.*, .tl_l(), .rp_cons(),
   .mmu_l_req_valid(),.mmu_l_req_vaddr(),.mmu_l_req_idx(),
   .mmu_s_req_valid(),.mmu_s_req_vaddr(),.mmu_s_req_idx(),
   .s1_v(),.s1_replay(),.s1_stq(),.tl_s(),.tl_s_miss(),.srp_cons(),.pf_any());
 lp_l1b b(.*, .cam_en(),.cam_unk(),.l1_launch());
 lp_l2 c(.pl12(pl12_q),.sq(sq),.alive_w(alive_w),.dec(dec),.fwd_data());
 logic [NLD-1:0] sent, valid;
 logic [30:0] rid [NLD];
 logic [31:0] addr [NLD];
 always_ff @(posedge clk) begin
   sent <= dcl_req_valid;
   for (int i=0;i<NLD;i++) begin
     valid[i] <= l1[i].v && pipe8[l1[i].ldq];
     rid[i] <= dcl_req_id_o[i];
     addr[i] <= dcl_req_addr[i];
   end
 end
 always_comb begin
   consistent=1;
   duplicate=0;
   conflict=0;
   pageForward=0;
   for (int i=0;i<NLD;i++) begin
     if (sent[i]!=(dec[i].act==L2_DCW) || valid[i]!=pl12_q[i].v ||
         rid[i]!=31'({pl12_q[i].epoch,pl12_q[i].ldq}) || addr[i]!=pl12_q[i].paddr)
       consistent=0;
     for (int j=i+1;j<NLD;j++) begin
       if (pl12_q[i].v && pl12_q[j].v && pl12_q[i].ldq==pl12_q[j].ldq) begin
         if (pl12_q[i].epoch!=pl12_q[j].epoch) consistent=0;
         if (sent[i] && sent[j]) duplicate=1;
         if (sent[j] && dec[i].act==L2_WBD) begin
           conflict=1;
           if (pl12_q[i].tlb==TLB_PF) pageForward=1;
         end
       end
     end
   end
 end
endmodule
""")
files = [rtl/"common/ttg_cfg_pkg.sv", rtl/"common/ttg_onehot_to_idx.sv"]
files += [lsu/(n+".sv") for n in "lsu_pkg lp_pkg lp_ffs_p lp_ovl lp_cam lp_l1 lp_l1b lp_l2".split()]
d = yosys.Design()
for cmd in ("read_slang -DSYNTHESIS --unroll-limit 200000 --top Launch "+" ".join(map(str,files+[src])),
            "hierarchy -top Launch", "flatten", "memory_map", "opt -fast", "check -assert",
            "sat -seq 2 -prove-skip 1 -prove consistent 1 -verify -timeout 90",
            *(f"sat -seq 2 -prove-skip 1 -prove {name} 0 -falsify -timeout 90"
              for name in ("duplicate", "conflict", "pageForward"))):
    yosys.run_pass(cmd, d)
