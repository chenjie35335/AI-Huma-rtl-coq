// Within core_top. Feed the *actual* ITLB response to the fetch tracker.
// The TLB slot is selected by the DUT, including ASID/global, megapage,
// duplicate match priority, and same-cycle refill before table lookups.
`define HUMA_ITLB u_front.u_front.u_icache.u_itlb.u_core
wire [31:0] huma_ipte_d1, huma_ipte_a1, huma_ipte_d0, huma_ipte_a0;
wire huma_ipte_v1, huma_ipte_v0;
logic [129:0] huma_islot [ITLB_ENTRIES], huma_iread;
always_ff @(posedge clk) begin
  if (rst_n && `HUMA_ITLB.u_store.write_en)
    huma_islot[`HUMA_ITLB.u_store.repl_q] <= huma_iwalk_response;
end
always_comb begin
  huma_iread = '0;
  if (`HUMA_ITLB.resp_valid[0] && !`HUMA_ITLB.g_lane[0].u_lane.bare) begin
    if (`HUMA_ITLB.g_lane[0].u_lane.refill_match || `HUMA_ITLB.lane_resp_consumed[0])
      huma_iread = huma_iwalk_response;
    else for (int i = 0; i < ITLB_ENTRIES; i++)
      if (`HUMA_ITLB.g_lane[0].u_lookup.match_first[i]) huma_iread = huma_islot[i];
  end
end
assign {huma_ipte_v1, huma_ipte_a1, huma_ipte_d1,
        huma_ipte_v0, huma_ipte_a0, huma_ipte_d0} = huma_iread;
`undef HUMA_ITLB
