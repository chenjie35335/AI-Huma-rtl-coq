#!/usr/bin/env python3
"""Check four-way lp_l1 compaction for a symbolic LDQ row with arbitrary requests."""
from pathlib import Path
import subprocess
from huma_smt_comb import check, wire

out = Path("build/huma-l1-smt")
out.mkdir(parents=True, exist_ok=True)
subprocess.run(["bash", "scripts/huma_rv32.sh"], check=True)
rtl = Path("build/rv32/rtl")
lsu = rtl / "backend/lsu"
sources = [rtl / "common/ttg_cfg_pkg.sv"] + [lsu / (n+".sv") for n in ("lsu_pkg", "lp_pkg", "lp_l1")]
# Mirror the input declarations only. All outputs below come from the actual unit.
header = sources[-1].read_text().split("module lp_l1", 1)[1].split("output logic", 1)[0]
(out / "Direct.sv").write_text("module Direct"+header+"""
 input logic [LQW-1:0] q,
 output logic badCount, badOrder, badConsumed, badPf, badHit,
              agag, agrp, rprp, deadSkip, blocked, pfAlias);
 lp_l1in_t l1 [NLD];
 lp_tl_t tl_l [NLD];
 logic [1:0] l_tlb [NLD];
 logic l_hit [NLD];
 logic [NRP-1:0] rp_cons;
 lp_l1 dut(.*,
   .mmu_l_req_valid(),.mmu_l_req_vaddr(),.mmu_l_req_idx(),
   .mmu_s_req_valid(),.mmu_s_req_vaddr(),.mmu_s_req_idx(),
   .l_paddr(),.l_mmio(),.s1_v(),.s1_replay(),.s1_stq(),.tl_s(),.tl_s_miss(),.srp_cons(),.pf_any());
 logic [NLD-1:0] from_ag, from_rp, faults, live;
 logic [NRP-1:0] admitted;
 integer used, requests, replays;
 always_comb begin
   requests=0;
   replays=0;
   used=$countones(ag_acc);
   badConsumed=0;
   for (int i=0;i<NLD;i++)
     if (ag_acc[i] && ag[i].ldq==q) requests++;
   for (int r=0;r<NRP;r++) begin
     if (rp_cons[r]!=(rp_v[r] && used<NLD)) badConsumed=1;
     admitted[r]=rp_v[r] && rp_pipe[r] && used<NLD;
     if (admitted[r]) begin
       used++;
       if (rp_ldq[r]==q) replays++;
     end
   end
   badOrder=0;
   badPf=0;
   badHit=0;
   for (int i=0;i<NLD;i++) begin
     live[i]=l1[i].v && l1[i].ldq==q;
     from_ag[i]=live[i] && !l1[i].replay;
     from_rp[i]=live[i] && l1[i].replay;
     faults[i]=live[i] && tl_l[i].pf;
     if (l1[i].v!=(i<used) || (l1[i].v && l1[i].replay!=(i>=$countones(ag_acc)))) badOrder=1;
     if (tl_l[i].pf!=(l1[i].v && l_tlb[i]==TLB_PF)) badPf=1;
     if (l_hit[i]!=(l_tlb[i]==TLB_HIT) || l_tlb[i]==3) badHit=1;
   end
   badCount=$countones(from_ag)!=requests || $countones(from_rp)!=replays;
   agag=requests>=2;
   agrp=requests>0 && replays>0;
   rprp=replays>=2;
   deadSkip=|(rp_cons & ~rp_pipe) && replays>0;
   blocked=|(rp_v & rp_pipe & ~rp_cons);
   pfAlias=|(faults) && |(live & ~faults);
 end
endmodule
""")
bad = "badCount badOrder badConsumed badPf badHit".split()
cover = "agag agrp rprp deadSkip blocked pfAlias".split()
check(out, "compact", {n: wire(n) for n in bad+cover}, set(bad),
      "q ag_acc rp_v rp_pipe rp_cons admitted from_ag from_rp faults live", " ".join(map(str, sources)))
