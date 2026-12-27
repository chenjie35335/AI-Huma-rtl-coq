"""Bounded checks of the actual RV32 isu_iq_store, one observed slot."""
from pathlib import Path
import subprocess
from huma_smt_comb import yosys

subprocess.run(["bash", "scripts/huma_rv32.sh"], check=True)
rtl = Path("build/rv32/rtl")
out = Path("build/huma-load-busy")
out.mkdir(parents=True, exist_ok=True)
src = out / "Busy.sv"
src.write_text("""module Busy import ttg_cfg_pkg::*; import isu_pkg::*; (
 input logic clk, rst_n,
 input logic [5:0] hit, enq_wait1,
 input logic [TAG_NUM-1:0] woken, cancel_v,
 input isu_uop_t enq_uop[6],
 output logic ready, cancelled, awake);
 logic [63:0] slots[6], valid, avail;
 isu_uop_t data[64];
 op_set_t ops[64];
 for (genvar k=0;k<6;k++) assign slots[k] = {58'b0,hit[k],5'b0};
 isu_iq_store #(.SIZE(64),.DW(6)) dut(
 .clk,.rst_n,.enq_slot(slots),.enq_uop,.enq_wait1,.enq_wait2('0),.enq_wait3('0),
 .woken,.cancel_v,.issue_clear('0),.flush_all('0),.flush_br('0),
 .flush_br_mask('0),.clear_mask('0),.slot_valid(valid),.slot_ready(avail),
 .slot_uop(data),.slot_op(ops));
 assign ready=avail[5];
 assign cancelled=data[5].src1_en && cancel_v[data[5].src1_preg];
 assign awake=woken[data[5].src1_preg];
endmodule
""")
files = [rtl / path for path in ("common/ttg_cfg_pkg.sv", "common/ttg_onehot_mux.sv",
         "backend/isu/isu_pkg.sv", "backend/isu/isu_iq_store.sv")]
design = yosys.Design()
for cmd in ("read_slang -DSYNTHESIS --top Busy " + " ".join(map(str, files+[src])),
            "prep -top Busy -flatten", "opt -full", "check -assert"):
    yosys.run_pass(cmd, design)
# Reset, enqueue via lane 5, then cancel on cycle 3. No subsequent write.
for end, wake, result in [(3, 1, "verify"), (4, 1, "falsify"), (8, 0, "verify"),
                          (8, 1, "falsify")]:
    yosys.run_pass(f"sat -seq {end} -set rst_n 1 -set-at 1 rst_n 0 "
                   "-set hit 0 -set-at 2 hit 32 -set-at 3 cancelled 1 "
                   f"-set awake 0 -set-at 3 awake {wake} -prove-skip {end-1} "
                   f"-prove ready 0 -{result} -show hit,ready,cancelled,awake -timeout 40", design)
