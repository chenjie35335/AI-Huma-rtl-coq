"""Screen the sources of LDQ readiness on the staged RV32 entry, with free inputs."""
from pathlib import Path
from huma_smt_comb import yosys

rtl = Path("build/rv32/rtl")
lsu = rtl / "backend/lsu"
out = Path("build/huma-load-seen")
out.mkdir(parents=True, exist_ok=True)
src = out / "entry.sv"
row = (lsu / "lp_ldq_ent.sv").read_text()
row = row.replace("\n);", ",\n output logic bad6, bad9, erased, wake_gap, bad_entry, bad_wake, bad_clear\n);", 1)
src.write_text(row.replace("endmodule", """
 wire clear_seen = al || kill || rp_pick;
 wire hit_seen = rs_ok && rs_hit;
 assign erased = rst_n && (st_d == LS_WBP || st_d == LS_WB3) && clear_seen;
 assign bad6 = rst_n && st_d == LS_WBP &&
     !(st_q == LS_WBP || wbp_m || hit_seen || (rpw_a && ew.wbp));
 assign bad9 = rst_n && st_d == LS_WB3 &&
     !(st_q == LS_WB3 || hit_seen || (l2_ok && l2_dec.act == L2_WBD));
 assign wake_gap = rst_n && st_d == LS_WBP && rpw_a && ew.wbp && !ew.res_set;
 // Include the delayed writeback state. Keep the free early-wake port
 // separate from the local lp_wk instance, which produces wk_e.
 wire group_q = st_q == LS_SPD || st_q == LS_WBP || st_q == LS_WB3;
 wire group_d = st_d == LS_SPD || st_d == LS_WBP || st_d == LS_WB3;
 wire grant_source = !wb_go || group_q || wbp_m;
 assign bad_entry = rst_n && group_d && !group_q && grant_source &&
    !(wbp_m || hit_seen || (rpw_a && ew.wbp) || (l2_ok && l2_dec.act == L2_WBD));
 assign bad_wake = wake_gap && !w_port;
 assign bad_clear = rst_n && group_d && !al && (rp_pick || kill);
endmodule""", 1))
files = [rtl / "common/ttg_cfg_pkg.sv", rtl / "memsys/dcache/dcache_pkg.sv"]
files += [lsu / (n + ".sv") for n in "lsu_pkg lp_pkg lp_ovl lp_wk lp_ent_ms".split()]
design = yosys.Design()
for cmd in ("read_slang -DSYNTHESIS --top lp_ldq_ent " + " ".join(map(str, files+[src])),
            "hierarchy -top lp_ldq_ent", "flatten", "memory_map", "opt -full", "check -assert"):
    yosys.run_pass(cmd, design)
for signal in ("bad6", "erased", "wake_gap"):
    yosys.run_pass(f"sat -seq 1 -prove {signal} 0 -falsify -show {signal},st_q,st_d,al,kill,w_port -timeout 45", design)
for signal in ("bad9", "bad_entry", "bad_wake", "bad_clear"):
    yosys.run_pass(f"sat -seq 1 -prove {signal} 0 -verify -timeout 45", design)
