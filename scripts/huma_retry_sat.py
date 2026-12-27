#!/usr/bin/env python3
"""Check the per-port lifetime of an arbitrary LDQ number at DCache S1."""
from pathlib import Path
import subprocess
from huma_smt_comb import yosys

subprocess.run(["bash", "scripts/huma_rv32.sh"], check=True)
rtl = Path("build/rv32/rtl")
dc = rtl / "memsys/dcache"
out = Path("build/huma-retry-sat")
out.mkdir(parents=True, exist_ok=True)
src = out / "Retry.sv"
header = (dc/"dcache_s1.sv").read_text().split("module dcache_s1", 1)[1].split("\n);", 1)[0]
src.write_text("module Retry"+header+"""
,
 input logic [5:0] q,
 input logic [62:0] token,
 output logic first_clears, drains, balanced, conserved, distinct, stale, parked, disciplined);
 dcache_s1 dut(.*);
 logic [NLD-1:0] real_q, carry, present, actual, delayed, retried;
 logic [NLD-1:0] waiting, first, check_first;
 logic quiet, check_quiet;
 logic [2:0] previous_count;
 assign waiting=retry_busy[NLD-1:0] | retry_issue[NLD-1:0];
 assign first=waiting & (~waiting + 1'b1);
 assign quiet=!fr_valid && !(|ld_req_valid) && !(|blocked[NLD-1:0]);
 always_ff @(posedge clk) begin
   check_first<=first & ~blocked[NLD-1:0] & ~ld_req_valid & {NLD{!fr_valid}};
   check_quiet<=quiet;
   previous_count<=$countones(waiting);
 end
 assign first_clears=!(|(check_first & waiting));
 assign drains=!check_quiet || !(|waiting) || $countones(waiting)<previous_count;
 logic [5:0] past_q;
 logic [62:0] past_token;
 logic [NLD-1:0][1:0] before_count, after_count, target;
 always_comb begin
   for (int i=0;i<NLD;i++) begin
     before_count[i]=
       {1'b0,ld_req_valid[i] && {ld_req_id[i],ld_req_addr[i]}=={1'b0,token}} +
       {1'b0,retry_busy[i] && {dut.rty_id_q[i],dut.rty_addr_q[i]}=={1'b0,token}} +
       {1'b0,retry_issue[i] && {slot_id[i],slot_addr[i]}=={1'b0,token}};
     after_count[i]=
       {1'b0,slot_valid[i] && {slot_id[i],slot_addr[i]}=={1'b0,past_token}} +
       {1'b0,retry_busy[i] && {dut.rty_id_q[i],dut.rty_addr_q[i]}=={1'b0,past_token}};
   end
 end
 assign balanced=target==after_count;
 logic [NLD-1:0] expected;
 always_ff @(posedge clk) begin
   past_q <= q;
   past_token <= token;
   target <= rst_n ? before_count : '0;
   expected <= rst_n ? real_q | carry : '0;
 end
 always_comb begin
   distinct=1;
   stale=0;
   disciplined=1;
   for (int i=0;i<NLD;i++) begin
     real_q[i]=ld_req_valid[i] && !ld_req_id[i][31] && ld_req_id[i][5:0]==q;
     delayed[i]=retry_busy[i] && !dut.rty_id_q[i][31] && dut.rty_id_q[i][5:0]==q;
     retried[i]=retry_issue[i] && slot_id[i][5:0]==q;
     carry[i]=delayed[i] || retried[i];
     present[i]=slot_valid[i] && !slot_id[i][31] && slot_id[i][5:0]==q;
     actual[i]=(slot_valid[i] && !slot_id[i][31] && slot_id[i][5:0]==past_q) ||
       (retry_busy[i] && !dut.rty_id_q[i][31] && dut.rty_id_q[i][5:0]==past_q);
     if (ld_req_valid[i] && (retry_busy[i] || i==3 || |ld_req_id[i][31:10])) disciplined=0;
     for (int j=0;j<i;j++) begin
       if (ld_req_valid[i] && ld_req_valid[j] && ld_req_id[i][5:0]==ld_req_id[j][5:0]) distinct=0;
       if (present[i] && present[j] && !slot_replayed[i] && !slot_replayed[j] &&
           slot_id[i][9:6]!=slot_id[j][9:6]) stale=1;
     end
   end
 end
 assign conserved=actual==expected;
 assign parked=|(delayed);
endmodule
""")
files = [rtl/"common/ttg_cfg_pkg.sv", dc/"dcache_pkg.sv", dc/"dcache_s1.sv", src]
d = yosys.Design()
for cmd in ("read_slang -DSYNTHESIS --top Retry "+" ".join(map(str, files)),
            "hierarchy -top Retry", "flatten", "memory_map", "opt -fast", "check -assert",
            "sat -seq 2 -prove-skip 1 -prove conserved 1 -prove balanced 1 -prove first_clears 1 -prove drains 1 -verify -timeout 45",
            *(f"sat -seq 4 -set-at 1 rst_n 0 -set q 5 -set blocked 0 -set distinct 1 "
              f"-set disciplined 1 -set pf_head_valid 0 -set fr_valid 0 -prove-skip 3 -prove {name} 0 "
              "-falsify -show q,real_q,carry,present,delayed,retried,slot_id,slot_replayed,ld_req_valid,ld_req_id,ld_req_addr -timeout 45"
              for name in ("stale", "parked"))):
    yosys.run_pass(cmd, d)
