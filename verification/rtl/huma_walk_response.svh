// In soc_top. PTW engine state advances on the memory clock with phase0.
// event_hit uses the ID *after* a possible same-cycle grant. A replay can
// change that ID. Ignore stale events, including responses after a flush.
`define HUMA_ENGINE u_mem.u_ptw.u_engine
logic [31:0] huma_grant_addr, huma_root_addr, huma_root_data;
logic [129:0] huma_walk_resp_q [2];
wire [31:0] huma_event_addr = `HUMA_ENGINE.grant_valid && `HUMA_ENGINE.issue_walk_read ?
    `HUMA_ENGINE.walk_read_addr : huma_grant_addr;
wire [31:0] huma_event_data = `HUMA_ENGINE.event_data;
wire [129:0] huma_walk_result = `HUMA_ENGINE.pte_level == 1'b1 ?
    {1'b1, huma_event_addr, huma_event_data, 65'b0} :
    {1'b1, huma_root_addr, huma_root_data, 1'b1, huma_event_addr, huma_event_data};
always_ff @(posedge clk) begin
  if (!rst_n) begin
    huma_grant_addr <= '0;
    huma_root_addr <= '0;
    huma_root_data <= '0;
  end else if (phase0) begin
    if (`HUMA_ENGINE.grant_valid && `HUMA_ENGINE.issue_walk_read)
      huma_grant_addr <= `HUMA_ENGINE.walk_read_addr;
    if (`HUMA_ENGINE.go_level0) begin
      huma_root_addr <= huma_event_addr;
      huma_root_data <= huma_event_data;
    end
  end
end
for (genvar c = 0; c < 2; c++) begin : g_huma_walk
  // Like ptw_walk_client.resp_valid_d, flush wins even over publication.
  // A TLB consuming an old response on a cancel sees the old pre-edge data.
  always_ff @(posedge clk) begin
    if (!rst_n) huma_walk_resp_q[c] <= '0;
    else if (phase0) begin
      if (u_mem.u_ptw.client_flush[c]) huma_walk_resp_q[c] <= '0;
      else if (`HUMA_ENGINE.client_publish[c]) huma_walk_resp_q[c] <= huma_walk_result;
      else if (u_mem.u_ptw.client_req_valid[c] || u_mem.u_ptw.client_resp_consumed[c])
        huma_walk_resp_q[c] <= '0;
    end
  end
end
wire [129:0] huma_iwalk_response = huma_walk_resp_q[1];
wire [129:0] huma_dwalk_response = huma_walk_resp_q[0];
`undef HUMA_ENGINE
