// Included inside the RV32 core_top. P1 accepts stores per ROB slot. The
// DCache ports are too late for this observation and may merge two writes.
logic [COMMIT_WIDTH-1:0] huma_store_valid, huma_store_ready;
logic [31:0] huma_store_addr [COMMIT_WIDTH], huma_store_vaddr [COMMIT_WIDTH];
logic [31:0] huma_store_data [COMMIT_WIDTH], huma_store_mask [COMMIT_WIDTH];
logic [5:0]  huma_store_width [COMMIT_WIDTH];
logic [4:0]  huma_store_full_strb [COMMIT_WIDTH];
logic [3:0]  huma_store_strb [COMMIT_WIDTH];
logic [31:0] huma_store_aligned_data [COMMIT_WIDTH];

for (genvar s = 0; s < COMMIT_WIDTH; s++) begin : g_huma_store
  logic [5:0] idx;
  lp_pkg::lp_stq_t entry;
  logic accepted;
  assign idx = rob_commit_commit_entry_uop_stq_idx[s];
  assign entry = u_back.u_lsu.g_pipe.u_pipe.u_core.sq[idx];
  assign accepted = u_back.u_lsu.g_pipe.u_pipe.u_core.u_ptr.cm_match[s];

  // lp_stq_ent.sup1. An interrupt can retire an incomplete head slot.
  assign huma_store_valid[s] = accepted && !rob_bcast_flush && !entry.suppress &&
                               (!entry.lrsc || entry.sc_pass);
  // Keep protocol errors visible. This diagnostic never gates the checker.
  assign huma_store_ready[s] = u_back.u_lsu.g_pipe.u_pipe.u_core.alive_w[idx] &&
      entry.va_v && entry.pa_v && entry.data_v && entry.wbd && !entry.pf &&
      !entry.cmt && !entry.done && entry.rob_idx == rob_commit_commit_entry_uop_rob_idx[s] &&
      entry.rob_flag == rob_commit_commit_entry_uop_rob_flag[s];
  assign huma_store_addr[s] = entry.paddr;
  assign huma_store_vaddr[s] = entry.vaddr;
  assign huma_store_data[s] = entry.data;
  assign huma_store_width[s] = 6'(lsu_pkg::mem_width(entry.func3[1:0])) << 3;
  assign huma_store_mask[s] = huma_store_width[s] == 6'd8  ? 32'h0000_00ff :
                              huma_store_width[s] == 6'd16 ? 32'h0000_ffff :
                              huma_store_width[s] == 6'd32 ? 32'hffff_ffff : 32'd0;
  // Same per-member functions as lp_wbuf. Keep bit 4 for crossing SH.
  assign huma_store_full_strb[s] = lsu_pkg::store_strb(entry.paddr[1:0], entry.func3[1:0]);
  assign huma_store_strb[s] = huma_store_full_strb[s][3:0];
  assign huma_store_aligned_data[s] = lsu_pkg::align_store_data(
      entry.data, entry.paddr[1:0], entry.func3[1:0]);
end
