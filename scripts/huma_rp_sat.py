#!/usr/bin/env python3
"""Check when lp_rp can create a duplicate live index, including reset witnesses."""
from pathlib import Path
import sys
from concurrent.futures import ThreadPoolExecutor
import subprocess
from huma_smt_comb import yosys

if len(sys.argv)==1:
    subprocess.run(["bash", "scripts/huma_rv32.sh"], check=True)
rtl = Path("build/rv32/rtl")
lsu = rtl / "backend/lsu"
out = Path("build/huma-rp-sat")
out.mkdir(parents=True, exist_ok=True)
src = out / "Replay.sv"
header = (lsu/"lp_rp.sv").read_text().split("module lp_rp", 1)[1].split("\n);", 1)[0]
wrapper = ("module Replay"+header+""",
 output logic separate, transition, repeated, missed);
 lp_rp dut(.*);
 logic [LQ-1:0] retained;
 logic collision, old_ok, pending;
 always_comb begin
   separate=1;
   retained=0;
   for (int i=0;i<NRP;i++) begin
     if (rp_v_q[i] && !rp_cons[i] && !empty8[rp_ldq_q[i]]) retained[rp_ldq_q[i]]=1;
     for (int j=i+1;j<NRP;j++)
       if (rp_v_q[i] && rp_v_q[j] && rp_ldq_q[i]==rp_ldq_q[j]) separate=0;
   end
 end
 always_ff @(posedge clk) begin
   old_ok <= separate;
   collision <= rst_n && |(retained & rp_pick);
   pending <= rst_n && |(retained & rdy9);
 end
 assign transition=!old_ok || (separate==!collision);
 assign repeated=old_ok && !separate;
 assign missed=old_ok && pending && separate;
endmodule
""")
if len(sys.argv)==1:
    src.write_text(wrapper)
files = [rtl/"common"/(n+".sv") for n in ("ttg_cfg_pkg","ttg_first_set","ttg_onehot_to_idx")]
files += [lsu/(n+".sv") for n in ("lsu_pkg","lp_pkg","lp_ffs","lp_pickn","lp_rp")]
d = yosys.Design()
for cmd in ("read_slang -DSYNTHESIS --top Replay "+" ".join(map(str,files+[src])),
            "hierarchy -top Replay", "flatten", "memory_map", "opt -fast", "check -assert",
           ):
    yosys.run_pass(cmd, d)
if len(sys.argv)==2:
    ptr = int(sys.argv[1])
    assert 0 <= ptr < 64
    yosys.run_pass(f"sat -seq 2 -set-at 1 dut.rp_ptr_q {ptr} -prove-skip 1 -prove transition 1 -verify -timeout 45", d)
    sys.exit(0)


def verify(ptr):
    log = out / f"ptr_{ptr}.log"
    with log.open("w") as f:
        subprocess.run([sys.executable, __file__, str(ptr)], stdout=f, stderr=subprocess.STDOUT,
                       check=True, timeout=65)
    if "no model found: SUCCESS!" not in log.read_text():
        raise RuntimeError(str(log))


with ThreadPoolExecutor(16) as pool:
    list(pool.map(verify, range(64)))
print("All 64 round-robin positions verified", flush=True)
for cmd in ("sat -seq 2 -set-at 1 rst_n 0 -prove-skip 1 -prove separate 1 -verify -timeout 30",
            *(f"sat -seq 4 -set-at 1 rst_n 0 -prove-skip 3 -prove {name} 0 -falsify "
              "-show rp_v_q,rp_ldq_q,rp_cons,empty8,rdy9,rp_pick,retained,separate -timeout 45"
              for name in ("repeated", "missed"))):
    yosys.run_pass(cmd, d)
