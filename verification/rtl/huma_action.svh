// Included in soc_top. Sample the ROB window at the CPU edge, then use
// the updated PRF and the preceding slots' effects for operand reads.
`include "huma_walk.svh"
`include "huma_privilege.svh"

logic [COMMIT_WIDTH-1:0] huma_retired;
always_ff @(posedge clk_cpu) begin
  huma_retired <= u_core.huma_valid;
  if (rst_n) begin
    assert (u_core.huma_gpr_consistent);
    assert (u_core.huma_csr_trap == u_core.huma_csr_exception);
  end
end

`include "huma_slot_wires.svh"
for (genvar k = 0; k < COMMIT_WIDTH; k++) begin : g_huma_action
  logic [31:0] pc, npc, inst, fetched, ra, rd, wa, wd, ipa;
  logic [5:0] rw, ww;
  logic rv, wv, fetch_ok, fence_i, sfence, fence;
  logic [31:0] pte_addr [6], pte_data [6];
  logic pte_valid [6];

  always_ff @(posedge clk_cpu) begin
    pc <= u_core.huma_pc[k];
    npc <= u_core.huma_npc[k];
    inst <= u_core.huma_inst[k];
    rv <= u_core.huma_load_valid[k];
    ra <= u_core.huma_load_paddr[k];
    rd <= u_core.huma_load_data[k];
    rw <= u_core.huma_load_width[k];
    wv <= u_core.huma_store_valid[k];
    wa <= u_core.huma_store_addr[k];
    wd <= u_core.huma_store_data[k];
    ww <= u_core.huma_store_width[k];
    ipa <= u_core.huma_fetch_pa[k];
    fetch_ok <= u_core.huma_fetch_valid[k];
    fetched <= u_core.huma_fetch_word[k];
    fence_i <= rob_bcast_fence_i;
    sfence <= rob_bcast_fence;
    fence <= rob_commit_commit_entry_uop_type[k] == rob_pkg::ITYPE_FENCE &&
             !u_core.u_back.lsu2rob_committed_store_pending && !rob_bcast_exception;
    if (rst_n && u_core.huma_store_valid[k]) begin
      assert (u_core.huma_valid[k]);
      assert (u_core.huma_store_ready[k]);
    end
    if (rst_n && u_core.huma_load_valid[k]) begin
      assert (u_core.huma_valid[k]);
      assert (u_core.huma_load_ready[k]);
    end
  end
  for (genvar t = 0; t < 6; t++) begin : g_pte
    always_ff @(posedge clk_cpu) begin
      pte_valid[t] <= huma_pte_valid[k][t];
      pte_addr[t] <= huma_pte_addr[k][t];
      pte_data[t] <= huma_pte_data[k][t];
    end
  end

  wire [4:0] rs1 = inst[19:15];
  wire [4:0] rs2 = inst[24:20];
  wire [31:0] src1, src2;
  if (k == 0) begin
    assign src1 = u_core.huma_gpr_before[rs1];
    assign src2 = u_core.huma_gpr_before[rs2];
  end else begin
    assign src1 = u_core.huma_gpr_after[k-1][rs1];
    assign src2 = u_core.huma_gpr_after[k-1][rs2];
  end
  // CSR instructions, traps and xRET retire alone. Charge asynchronous
  // updates once, at the last slot, even in a full eight-slot window.
  wire last_slot;
  if (k == COMMIT_WIDTH-1) assign last_slot = 1'b1;
  else assign last_slot = !huma_retired[k+1];
  `include "huma_slot_assign.svh"
end

// Quantify over all values of huma_sel at each sample. Invalid slots
// retain valid=0. Selection has no effect on any slot's captured state.
`include "huma_checker_ports.svh"
