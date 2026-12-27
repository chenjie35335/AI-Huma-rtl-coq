// core_top, rv32-legacy compact ROB. Observe the combinational commit window
// before its active edge. Interrupts also consume slot 0 as a checker event.
// Keep the dispatch instruction separately because BRU and LSU write-backs
// replace diag_val with a target, an address, or a trap value (rob_apply_event).
logic [COMMIT_WIDTH-1:0] huma_valid;
logic [31:0] huma_pc [COMMIT_WIDTH];
logic [31:0] huma_inst [COMMIT_WIDTH];
logic [31:0] huma_npc [COMMIT_WIDTH];
logic [31:0] huma_inst_q [ROB_NUM];

for (genvar b = 0; b < ROB_BANK_NUM; b++) begin : g_huma_bank
  for (genvar l = 0; l < ROB_LINE_NUM; l++) begin : g_huma_line
    localparam int IDX = l * ROB_BANK_NUM + b;
    // rob_entry.uop_q prioritizes fire over all write-backs. A flush
    // clears validity separately, so the payload needs no flush clear.
    always_ff @(posedge clk) begin
      if (!rst_n) huma_inst_q[IDX] <= '0;
      else if (u_back.u_rob.g_cpt.u_core.g_bank[b].g_line[l].u_entry.fire_we)
        huma_inst_q[IDX] <= u_back.u_rob.g_cpt.u_core.bank_uop[b].diag_val;
    end
  end
end

assign huma_valid = rob_commit_commit_entry_valid & {COMMIT_WIDTH{rst_n}};
for (genvar k = 0; k < COMMIT_WIDTH; k++) begin : g_huma_pc
  logic ctl;
  assign ctl = rob_commit_commit_entry_uop_type[k] == rob_pkg::ITYPE_BR ||
               rob_commit_commit_entry_uop_type[k] == rob_pkg::ITYPE_JAL ||
               rob_commit_commit_entry_uop_type[k] == rob_pkg::ITYPE_JALR;
  assign huma_pc[k] = ftq_commit_info_resp_pc[k];
  assign huma_inst[k] = huma_inst_q[rob_commit_commit_entry_uop_rob_idx[k]];
  // A commit flush overrides every BRU result, including an interrupted
  // branch that has not executed. A speculative mispredict alone must
  // never override a committed PC. BRU includes the not-taken result.
  assign huma_npc[k] = rob_bcast_flush ? out_redirect_pc :
                       ctl ? out_commit_entry_uop_diag_val[k] :
                       huma_pc[k] + (ftq_commit_info_resp_is_rvc[k] ? 32'd2 : 32'd4);
end

`ifdef HUMA_PC_CONTINUITY
// Independently check the reconstructed successor against the next FTQ
// observation. Keep the last valid slot through bubbles, including redirects.
logic huma_seen_q;
logic [31:0] huma_expected_pc_q;
always_ff @(posedge clk) begin
  if (!rst_n) begin
    huma_seen_q <= 1'b0;
    huma_expected_pc_q <= '0;
  end else begin
    if (huma_valid[0] && huma_seen_q) assert (huma_pc[0] == huma_expected_pc_q);
    if (rob_bcast_flush) assert (huma_valid == COMMIT_WIDTH'(1));
    for (int i = 1; i < COMMIT_WIDTH; i++) begin
      if (huma_valid[i]) assert (huma_valid[i-1] && huma_pc[i] == huma_npc[i-1]);
    end
    for (int i = 0; i < COMMIT_WIDTH; i++) begin
      if (huma_valid[i]) begin
        huma_seen_q <= 1'b1;
        huma_expected_pc_q <= huma_npc[i];
      end
    end
  end
end
`endif
