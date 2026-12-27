// Included inside rv32-legacy core_top.  Capture commit ports on the same
// rising edge as the INT architectural RAT.  Read the *new* PRF afterwards,
// including writes on that edge (as in tb/soc/soc_tb.cpp fm_flush).
// A tag of zero supplies zero even if reg_file_q[0] was physically written
// (prf_bypass.src_preg == 0).  Do not drop move-eliminated destinations.
logic [XLEN_BITS-1:0] huma_gpr_arch [ARF_NUM];
logic [XLEN_BITS-1:0] huma_gpr_before [ARF_NUM];
logic [XLEN_BITS-1:0] huma_gpr_after [COMMIT_WIDTH][ARF_NUM];
logic [COMMIT_WIDTH-1:0] huma_gpr_we;
logic [4:0] huma_gpr_rd [COMMIT_WIDTH];
logic [PRF_IDX_WIDTH-1:0] huma_gpr_preg [COMMIT_WIDTH];
logic [XLEN_BITS-1:0] huma_gpr_wdata [COMMIT_WIDTH];
logic [ARF_NUM-1:0] huma_gpr_agree;
logic huma_gpr_consistent;

for (genvar k = 0; k < COMMIT_WIDTH; k++) begin : g_huma_gpr_commit
  // Full 6-bit index check excludes the extra pseudo-RAT entry 32.
  wire [AREG_IDX_WIDTH-1:0] rd = u_back.u_ren.u_core.u_rat.commit_areg[k];
  always_ff @(posedge clk) begin
    if (!rst_n) begin
      huma_gpr_we[k]   <= 1'b0;
      huma_gpr_rd[k]   <= '0;
      huma_gpr_preg[k] <= '0;
    end else begin
      huma_gpr_we[k] <= u_back.u_ren.u_core.u_rat.reclaim[k] &&
                        rd != '0 && rd < AREG_IDX_WIDTH'(ARF_NUM);
      huma_gpr_rd[k] <= rd[4:0];
      huma_gpr_preg[k] <= u_back.u_ren.u_core.u_rat.commit_preg[k];
    end
  end
  assign huma_gpr_wdata[k] = huma_gpr_preg[k] == '0 ? '0 :
      u_back.u_prf.u_regfile.reg_file_q[huma_gpr_preg[k]];
end

for (genvar r = 0; r < ARF_NUM; r++) begin : g_huma_gpr_entry
  wire [PRF_IDX_WIDTH-1:0] tag = u_back.u_ren.u_core.u_rat.arch_q[r];
  assign huma_gpr_arch[r] = (r == 0 || tag == '0) ? '0 :
      u_back.u_prf.u_regfile.reg_file_q[tag];
  always_ff @(posedge clk) begin
    if (!rst_n) huma_gpr_before[r] <= '0;
    else        huma_gpr_before[r] <= huma_gpr_arch[r];
  end
  always_comb begin
    logic [XLEN_BITS-1:0] prior;
    prior = huma_gpr_before[r];
    for (int k = 0; k < COMMIT_WIDTH; k++) begin
      if (huma_gpr_we[k] && huma_gpr_rd[k] == 5'(r)) prior = huma_gpr_wdata[k];
      huma_gpr_after[k][r] = prior;
    end
  end
  // Keep a separate check on real state, including old mappings which
  // must not change when an unrelated speculative PRF write occurs.
  assign huma_gpr_agree[r] = huma_gpr_after[COMMIT_WIDTH-1][r] == huma_gpr_arch[r];
end
assign huma_gpr_consistent = &huma_gpr_agree;
