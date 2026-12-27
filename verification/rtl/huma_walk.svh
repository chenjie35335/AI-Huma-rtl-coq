`include "huma_walk_response.svh"

// Store raw PTEs alongside the DTLB's physical slots. The DUT's own
// match_first includes entry_valid, so reset/fence never expose stale slots.
// A cache hit need not use today's root (global pages and SATP writes
// without SFENCE.VMA). The original physical PTE addresses are preserved
// so the checker will detect, rather than silently repair, this difference.
`define HUMA_DTLB u_core.u_back.u_dtlb.u_core
`define HUMA_PIPE u_core.u_back.u_lsu.g_pipe.u_pipe.u_core
localparam int HUMA_DPORTS = LSU_LDU_COUNT + LSU_STA_COUNT;
logic [129:0] huma_dslot [DTLB_ENTRIES];
always_ff @(posedge clk_cpu) begin
  if (rst_n && `HUMA_DTLB.u_store.write_en)
    huma_dslot[`HUMA_DTLB.u_store.repl_q] <= huma_dwalk_response;
end

logic [129:0] huma_dread [HUMA_DPORTS];
logic [HUMA_DPORTS-1:0] huma_done, huma_dflag;
logic [ROB_IDX_WIDTH-1:0] huma_didx [HUMA_DPORTS];
for (genvar p = 0; p < HUMA_DPORTS; p++) begin : g_huma_dport
  always_comb begin
    huma_dread[p] = '0;
    if (`HUMA_DTLB.resp_valid[p] && !`HUMA_DTLB.g_lane[p].u_lane.bare) begin
      if (`HUMA_DTLB.g_lane[p].u_lane.refill_match || `HUMA_DTLB.lane_resp_consumed[p])
        huma_dread[p] = huma_dwalk_response;
      else for (int i = 0; i < DTLB_ENTRIES; i++)
        if (`HUMA_DTLB.g_lane[p].u_lookup.match_first[i]) huma_dread[p] = huma_dslot[i];
    end
  end
  // Track the LSU acceptance, including page faults that never access L1D.
  if (p < LSU_LDU_COUNT) begin : g_ld
    wire [LDQ_IDX_WIDTH-1:0] idx = `HUMA_PIPE.l1[p].ldq;
    assign huma_done[p] = `HUMA_PIPE.tl_l[p].hit || `HUMA_PIPE.tl_l[p].pf;
    assign huma_didx[p] = `HUMA_PIPE.ldq_q[idx].rob_idx;
    assign huma_dflag[p] = `HUMA_PIPE.ldq_q[idx].rob_flag;
  end else begin : g_st
    localparam int S = p - LSU_LDU_COUNT;
    wire [STQ_IDX_WIDTH-1:0] idx = `HUMA_PIPE.s1_stq[S];
    assign huma_done[p] = `HUMA_PIPE.tl_s[S].hit || `HUMA_PIPE.tl_s[S].pf;
    assign huma_didx[p] = `HUMA_PIPE.sq[idx].rob_idx;
    assign huma_dflag[p] = `HUMA_PIPE.sq[idx].rob_flag;
  end
end
`undef HUMA_DTLB
`undef HUMA_PIPE

// Keep a translation until ROB reuse, independent of TLB eviction,
// same-VPN refill, and LDQ recycling. Allocation overrides stale feedback.
logic [129:0] huma_drob [ROB_NUM];
logic [ROB_NUM-1:0] huma_drob_flag;
for (genvar b = 0; b < ROB_BANK_NUM; b++) begin : g_huma_db
  for (genvar l = 0; l < ROB_LINE_NUM; l++) begin : g_huma_dl
    localparam int R = l * ROB_BANK_NUM + b;
    always_ff @(posedge clk_cpu) begin
      if (!rst_n || u_core.u_back.u_rob.g_cpt.u_core.g_bank[b].g_line[l].u_entry.fire_we) begin
        huma_drob[R] <= '0;
        huma_drob_flag[R] <= 1'b0;
      end else for (int p = 0; p < HUMA_DPORTS; p++) begin
        if (huma_done[p] && huma_didx[p] == ROB_IDX_WIDTH'(R)) begin
          huma_drob[R] <= huma_dread[p];
          huma_drob_flag[R] <= huma_dflag[p];
        end
      end
    end
  end
end

logic huma_pte_valid [COMMIT_WIDTH][6];
logic [31:0] huma_pte_addr [COMMIT_WIDTH][6], huma_pte_data [COMMIT_WIDTH][6];
for (genvar k = 0; k < COMMIT_WIDTH; k++) begin : g_huma_pte
  wire [ROB_IDX_WIDTH-1:0] idx = rob_commit_commit_entry_uop_rob_idx[k];
  wire same_tag = huma_drob_flag[idx] == rob_commit_commit_entry_uop_rob_flag[k];
  assign {huma_pte_valid[k][1], huma_pte_addr[k][1], huma_pte_data[k][1],
          huma_pte_valid[k][2], huma_pte_addr[k][2], huma_pte_data[k][2]} =
      same_tag ? huma_drob[idx] : '0;
  for (genvar f = 0; f < 2; f++) begin : g_i
    assign huma_pte_valid[k][5-f] = u_core.huma_ipte_valid[k][f];
    assign huma_pte_addr[k][5-f] = u_core.huma_ipte_addr[k][f];
    assign huma_pte_data[k][5-f] = u_core.huma_ipte_data[k][f];
  end
  // No level 2 in Sv32.
  for (genvar n = 0; n < 2; n++) begin : g_pad
    assign huma_pte_valid[k][3*n] = 1'b0;
    assign huma_pte_addr[k][3*n] = '0;
    assign huma_pte_data[k][3*n] = '0;
  end
end
