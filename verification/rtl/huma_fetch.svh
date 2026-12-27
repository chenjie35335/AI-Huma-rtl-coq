// rv32-legacy, RVC_ENABLE=0. icache_resp.g_word clips a group at
// the end of one 64-byte line. No valid lane can cross the page.
// Preserve the I-cache word separately from the ROB instruction.
logic [COMMIT_WIDTH-1:0] huma_fetch_valid;
logic [31:0] huma_fetch_pa [COMMIT_WIDTH];
logic [31:0] huma_fetch_word [COMMIT_WIDTH];

`ifdef HUMA_WALK
`include "huma_walk_fetch.svh"
logic huma_ipte_valid [COMMIT_WIDTH][2];
logic [31:0] huma_ipte_addr [COMMIT_WIDTH][2];
logic [31:0] huma_ipte_data [COMMIT_WIDTH][2];

typedef struct packed {
  logic [1:0] valid;
  logic [1:0][31:0] addr;
  logic [1:0][31:0] data;
} huma_itlb_path_t;

huma_itlb_path_t huma_itlb_live, huma_itlb_saved;
assign huma_itlb_live.valid = {huma_ipte_v1, huma_ipte_v0};
assign huma_itlb_live.addr = {huma_ipte_a1, huma_ipte_a0};
assign huma_itlb_live.data = {huma_ipte_d1, huma_ipte_d0};

// icache_idle captures r_n.ppn for a registered lookup. An I-cache
// miss can complete long after the PTW response has disappeared.
always_ff @(posedge clk) begin
  if (!rst_n) huma_itlb_saved <= '0;
  else if (u_front.u_front.u_icache.u_ctl.is_idle &&
           u_front.u_front.u_icache.u_ctl.r_q.req_valid &&
           u_front.u_front.u_icache.ppn_valid &&
           !u_front.u_front.u_icache.page_fault &&
           !u_front.u_front.u_icache.u_ctl.kill1)
    huma_itlb_saved <= huma_itlb_live;
end
`endif

typedef struct packed {
  logic [31:0] va;
  logic [19:0] ppn;
  logic fault;
  logic [FETCH_WIDTH-1:0] lanes;
  logic [FETCH_WIDTH-1:0][31:0] words;
`ifdef HUMA_WALK
  huma_itlb_path_t path;
`endif
} huma_fetch_group_t;

huma_fetch_group_t huma_ic, huma_dec, huma_front, huma_hold_q, huma_alloc;
huma_fetch_group_t huma_iq_q [INST_FIFO_DEPTH];
huma_fetch_group_t huma_f2b_q [F2B_FIFO_DEPTH];
huma_fetch_group_t huma_ftq_q [FTQ_SIZE];
assign huma_ic.va = u_front.u_front.ic_fetch_pc;
assign huma_ic.ppn = u_front.u_front.u_icache.u_ctl.is_idle ?
    u_front.u_front.u_icache.ppn : u_front.u_front.u_icache.u_ctl.r_q.ppn;
assign huma_ic.fault = u_front.u_front.u_icache.resp_page_fault;
assign huma_ic.lanes = u_front.u_front.ic_inst_valid;
for (genvar f = 0; f < FETCH_WIDTH; f++) begin : g_huma_ic_word
  assign huma_ic.words[f] = u_front.u_front.ic_fetch_group[f];
end
`ifdef HUMA_WALK
assign huma_ic.path = u_front.u_front.u_icache.u_ctl.is_idle ?
    huma_itlb_live : huma_itlb_saved;
`endif

// Mirror the actual memory writes, including pushes on a clear.
// The original pointers select live slots, so stale storage after
// refetch, recovery or reset need not be reset separately.
always_ff @(posedge clk) begin
  if (u_front.u_front.u_fetch_buf.u_inst_fifo.u_fifo.wr_en)
    huma_iq_q[u_front.u_front.u_fetch_buf.u_inst_fifo.u_fifo.wr_slot] <= huma_ic;
  if (u_front.u_front.u_pred_path.u_f2b_fifo.u_fifo.wr_en)
    huma_f2b_q[u_front.u_front.u_pred_path.u_f2b_fifo.u_fifo.wr_slot] <= huma_dec;
  if (!rst_n) huma_hold_q <= '0;
  else huma_hold_q <= huma_alloc;
  if (u_back.u_pre.u_pc.wr_en)
    huma_ftq_q[u_back.u_pre.u_pc.wr_idx] <= huma_alloc;
end
assign huma_dec = huma_iq_q[u_front.u_front.u_fetch_buf.u_inst_fifo.u_fifo.rd_ptr_q];
assign huma_front = u_front.u_front.f2b_use_bypass ? huma_dec :
    huma_f2b_q[u_front.u_front.u_pred_path.u_f2b_fifo.u_fifo.rd_ptr_q];
assign huma_alloc = u_front.u_f2b.can_read ? huma_front : huma_hold_q;

for (genvar c = 0; c < COMMIT_WIDTH; c++) begin : g_huma_fetch
  huma_fetch_group_t group_seen;
  wire [FTQ_OFFSET_WIDTH-1:0] lane = u_back.rob_commit_commit_entry_uop_ftq_offset[c];
  wire [31:0] va = group_seen.va + (32'(lane) << 2);
  assign group_seen = huma_ftq_q[u_back.rob_commit_commit_entry_uop_ftq_idx[c]];
  // RiscvTrans handles interrupts before calling iFetchTrans. A data
  // exception still has a successful instruction address translation.
  assign huma_fetch_valid[c] = huma_valid[c] && !huma_csr_interrupt && !group_seen.fault;
  assign huma_fetch_pa[c] = {group_seen.ppn, va[11:0]};
  assign huma_fetch_word[c] = group_seen.words[lane];
`ifdef HUMA_WALK
  for (genvar level = 0; level < 2; level++) begin : g_path
    assign huma_ipte_valid[c][level] = huma_valid[c] && !huma_csr_interrupt &&
        group_seen.path.valid[level];
    assign huma_ipte_addr[c][level] = group_seen.path.addr[level];
    assign huma_ipte_data[c][level] = group_seen.path.data[level];
  end
`endif
  always @(posedge clk) begin
    if (huma_valid[c]) begin
      assert (group_seen.lanes[lane]);
      assert (va == huma_pc[c]);
      assert (va[31:6] == group_seen.va[31:6]);
      assert (group_seen.fault == rob_commit_commit_entry_uop_page_fault_inst[c]);
    end
  end
end
