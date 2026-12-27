#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
z3 scripts/huma_seq_line.smt2
rtl=build/rv32/rtl
out=build/huma_seq_line
mkdir -p "$out"
cat >"$out/test.sv" <<'SV'
module test;
  logic [31:0] pc, fetch_pc, seq_next_pc;
  logic single;
  logic [7:0] inst_valid;
  icache_resp resp(.resp_valid(1'b1), .resp_pc(pc), .resp_page_fault(1'b0),
    .resp_single_word(single), .resp_line('0), .fetch_pc, .inst_valid,
    .page_fault_inst(), .fetch_group(), .upper_ok());
  sequential_next_pc seq(.clk(1'b0), .rst_n(1'b1), .fetch_pc, .inst_valid, .seq_next_pc);
  initial begin
    int cur;
    for (int i=0; i<256; ++i) begin
      single = i[6];
      pc = {i[7] ? 26'h3ffffff : 26'h2000000, i[5:0]};
      #1;
      cur = pc + 4*($countones(inst_valid)-1);
      if ((seq_next_pc != cur+4) != (cur[5:0]>60)) $fatal(1, "pc=%h",pc);
      if (pc == 32'h8000003e && !single)
        $display("pc=%h valid=%h pc+4=%h seq=%h",pc,inst_valid,cur+4,seq_next_pc);
    end
    $display("256/256 cases passed");
    $finish;
  end
endmodule
SV
verilator -Wno-WIDTHEXPAND --binary --timing -j 4 --top-module test --Mdir "$out/obj" \
 "$rtl/common/ttg_cfg_pkg.sv" "$rtl/frontend/bpu/"{bpu_pkg,bpu_btb_pkg,bpu_stage_pkg}.sv "$rtl/frontend/front_pkg.sv" "$rtl/frontend/icache/icache_pkg.sv" \
 "$rtl/common/ttg_first_set.sv" "$rtl/common/ttg_onehot_to_idx.sv" \
 "$rtl/frontend/icache/icache_resp.sv" "$rtl/frontend/sequential_next_pc.sv" \
 "$out/test.sv" >"$out/build.log"
"$out/obj/Vtest"
