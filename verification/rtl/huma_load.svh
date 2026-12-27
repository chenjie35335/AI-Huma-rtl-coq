// rv32-legacy, LSU_PIPE=1, LP_L2[8]=1. Observe the data BEFORE load
// extraction. A bypassed load may have no successful DCache response.
// The reference shifts its input word by 8 * addr[1:0] then masks it.
logic [COMMIT_WIDTH-1:0] huma_load_valid, huma_load_ready;
logic [31:0] huma_load_addr [COMMIT_WIDTH], huma_load_paddr [COMMIT_WIDTH];
logic [31:0] huma_load_data [COMMIT_WIDTH];
logic [5:0] huma_load_width [COMMIT_WIDTH];

`define HUMA_LP u_back.u_lsu.g_pipe.u_pipe.u_core
`define HUMA_ENT `HUMA_LP.u_ldq.g_e[e].u_ent
`define HUMA_EARLY `HUMA_LP.u_ldq.g_l2w[p].g_on.u_wk

// RC_ADDR forwards the newly resolved store, RC_DATA the STD broadcast.
// 'wt' and 'off_a' count bytes from the start of the forwarding store.
logic [31:0] huma_ld_early [LSU_LDU_COUNT], huma_ld_forward [LSU_LDU_COUNT];
for (genvar p = 0; p < LSU_LDU_COUNT; p++) begin : g_huma_ld_src
  assign huma_ld_early[p] = `HUMA_EARLY.cause == lp_pkg::RC_ADDR ?
      `HUMA_EARLY.inf.data >> {`HUMA_EARLY.off_a, 3'b000} :
      `HUMA_EARLY.std_d >> {`HUMA_EARLY.wt, 3'b000};
  assign huma_ld_forward[p] = `HUMA_LP.u_l2.g_port[p].raw >>
      {`HUMA_LP.u_l2.g_port[p].off, 3'b000};
end

// Keep the last successful source for each LDQ allocation, including
// speculative results held in LS_SPD. A replay replaces the old source.
// Bypass a current response for write-back in the same cycle (MMIO).
logic [31:0] huma_ld_word [LDQ_SIZE];
logic [LDQ_SIZE-1:0] huma_ld_seen;
for (genvar e = 0; e < LDQ_SIZE; e++) begin : g_huma_ld_source
  logic [31:0] raw_q, raw, early;
  logic present_q, take;
  wire [4:0] lane = {`HUMA_ENT.f_q.vaddr[1:0], 3'b000};
  wire [31:0] late = `HUMA_ENT.u_wk.cause == lp_pkg::RC_ADDR ?
      `HUMA_ENT.u_wk.inf.data >> {`HUMA_ENT.u_wk.off_a, 3'b000} :
      `HUMA_ENT.u_wk.std_d >> {`HUMA_ENT.u_wk.wt, 3'b000};

  always_comb begin
    early = '0;
    raw = raw_q;
    take = 1'b0;
    for (int i = 0; i < LSU_LDU_COUNT; i++) begin
      if (`HUMA_LP.pl12_q[i].v && `HUMA_LP.pl12_q[i].ldq == LDQ_IDX_WIDTH'(e)) begin
        early = huma_ld_early[i];
        if (`HUMA_LP.wbd_l2[i] && `HUMA_LP.wbd_hasdata[i]) begin
          raw = huma_ld_forward[i] << lane;
          take = 1'b1;
        end
      end
    end
    if (`HUMA_ENT.rpw_a && `HUMA_ENT.ew.res_set) begin
      raw = (`HUMA_ENT.w_port ? early : late) << lane;
      take = 1'b1;
    end
    if (`HUMA_ENT.rs_ok && `HUMA_ENT.rs_hit) begin
      raw = `HUMA_ENT.rs_raw;
      take = 1'b1;
    end
    if (`HUMA_ENT.wbp_m) begin
      raw = `HUMA_ENT.mm_data << lane;
      take = 1'b1;
    end
  end
  assign huma_ld_word[e] = raw;
  assign huma_ld_seen[e] = take || present_q;
  always_ff @(posedge clk) begin
    if (!rst_n || `HUMA_ENT.al || `HUMA_ENT.kill || `HUMA_ENT.rp_pick) begin
      present_q <= 1'b0;
      raw_q <= '0;
    end else if (take) begin
      present_q <= 1'b1;
      raw_q <= raw;
    end
  end
end

// The LDQ is freed at WB, before retirement. EXU filters branch kills,
// lp_wb.ld_v excludes SC, and deferred write-backs do not complete the ROB.
typedef struct packed {
  logic seen, flag;
  logic [31:0] va, pa, data;
  logic [5:0] width;
} huma_ld_report_t;
huma_ld_report_t huma_ld_history [ROB_NUM];
huma_ld_report_t huma_ld_wb [LSU_LOAD_WB_WIDTH];
logic [ROB_IDX_WIDTH-1:0] huma_ld_idx [LSU_LOAD_WB_WIDTH];
logic [LSU_LOAD_WB_WIDTH-1:0] huma_ld_accept;

for (genvar p = 0; p < LSU_LOAD_WB_WIDTH; p++) begin : g_huma_ld_wb
  localparam int PORT = IQ_LD_PORT_BASE + p;
  wire [LDQ_IDX_WIDTH-1:0] idx = `HUMA_LP.u_wb.ld_i[p];
  lp_pkg::lp_ldq_t entry;
  assign entry = `HUMA_LP.ldq_q[idx];
  assign huma_ld_idx[p] = u_back.exu2rob_entry_uop_rob_idx[PORT];
  assign huma_ld_accept[p] = u_back.exu2rob_entry_valid[PORT] &&
      `HUMA_LP.u_wb.ld_v[p] && !u_back.exu2rob_entry_uop_rob_defer[PORT];
  assign huma_ld_wb[p].seen = huma_ld_seen[idx] && entry.pa_v &&
      !entry.pf && entry.rob_idx == huma_ld_idx[p];
  assign huma_ld_wb[p].flag = entry.rob_flag;
  assign huma_ld_wb[p].va = entry.vaddr;
  assign huma_ld_wb[p].pa = entry.paddr;
  assign huma_ld_wb[p].data = huma_ld_word[idx];
  assign huma_ld_wb[p].width = 6'(lsu_pkg::mem_width(entry.func3[1:0])) << 3;
end

// A branch redirect can recycle a ROB index even without toggling its
// wrap flag. Clear on each dispatch, not only on a full ROB wrap.
always_ff @(posedge clk) begin
  if (!rst_n || rob_bcast_flush) begin
    for (int i = 0; i < ROB_NUM; i++) huma_ld_history[i] <= '0;
  end else begin
    for (int p = 0; p < LSU_LOAD_WB_WIDTH; p++)
      if (huma_ld_accept[p]) huma_ld_history[huma_ld_idx[p]] <= huma_ld_wb[p];
    for (int d = 0; d < DECODE_WIDTH; d++)
      if (dis2rob_dis_fire[d] && u_back.rob2dis_ready)
        huma_ld_history[u_back.dis2rob_uop_rob_idx[d]] <= '0;
  end
end

for (genvar s = 0; s < COMMIT_WIDTH; s++) begin : g_huma_ld_commit
  huma_ld_report_t report;
  assign report = huma_ld_history[rob_commit_commit_entry_uop_rob_idx[s]];
  // A memory-order violation can flush successors on a successful load.
  // Suppress an exception/interrupt only. Loads to x0 must still be checked.
  assign huma_load_valid[s] = rob_commit_commit_entry_valid[s] &&
      rob_commit_commit_entry_uop_type[s] == dis_pkg::INST_LOAD && !rob_bcast_exception;
  assign huma_load_ready[s] = report.seen && report.flag == rob_commit_commit_entry_uop_rob_flag[s];
  assign huma_load_addr[s] = report.va;
  assign huma_load_paddr[s] = report.pa;
  assign huma_load_data[s] = report.data;
  assign huma_load_width[s] = report.width;
end
`undef HUMA_EARLY
`undef HUMA_ENT
`undef HUMA_LP
