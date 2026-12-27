// Exercise the unmodified rv32-legacy walker and I-TLB, with routed memory
// grants and responses driven here. Match soc_top's hierarchical names.
`default_nettype none
module huma_walk_tb import ttg_cfg_pkg::*; import memcpu_pkg::*; ();
  logic clk, rst_n, phase0;
  logic [1:0] client_req_valid;
  logic [19:0] client_req_vpn [2];
  logic [21:0] client_req_root_ppn [2];
  logic client_resp_consumed [2], client_flush [2];
  logic grant_valid, event_valid, wakeup_walk;
  logic [3:0] grant_req_id, event_req_id;
  logic [31:0] event_data;
  wire client_req_ready [2], client_resp_valid [2], client_resp_fault [2];
  wire [19:0] client_resp_vpn [2], client_resp_leaf_ppn [2];
  wire [7:0] client_resp_leaf_perm [2];
  wire client_resp_leaf_level [2];
  wire issue_walk_read;
  wire [31:0] walk_read_addr;
  logic d_req, d_consume, d_flush;
  assign client_req_valid[0] = d_req;
  assign client_req_vpn[0] = 20'h20c0f;
  assign client_req_root_ppn[0] = 22'h12345;
  assign client_resp_consumed[0] = d_consume;
  assign client_flush[0] = d_flush;
  if (1) begin : u_mem
    ptw_walk u_ptw (.cpu_en(phase0), .*);
  end
  `include "huma_walk_response.svh"

  logic itlb_flush, refetch, mmu_req_valid;
  logic [19:0] mmu_req_vtag;
  logic [31:0] csr_satp;
  wire ppn_valid, page_fault;
  wire [19:0] ppn;
  if (1) begin : u_front
    if (1) begin : u_front
      if (1) begin : u_icache
        icache_itlb #(.ENTRIES(ITLB_ENTRIES)) u_itlb (
          .clk, .rst_n, .itlb_flush, .refetch, .mmu_req_valid, .mmu_req_vtag, .csr_satp,
          .csr_privilege(2'd1), .csr_mxr(1'b0), .csr_sum(1'b0), .csr_mprv(1'b0), .csr_mpp(2'd0),
          .ptw_req_ready(client_req_ready[1]), .ptw_resp_valid(client_resp_valid[1]),
          .ptw_resp_fault(client_resp_fault[1]), .ptw_resp_vpn(client_resp_vpn[1]),
          .ptw_resp_leaf_level(client_resp_leaf_level[1]), .ptw_resp_leaf_ppn(client_resp_leaf_ppn[1]),
          .ptw_resp_leaf_perm(client_resp_leaf_perm[1]), .ppn_valid, .page_fault, .ppn,
          .ptw_req_valid(client_req_valid[1]), .ptw_req_vpn(client_req_vpn[1]),
          .ptw_req_root_ppn(client_req_root_ppn[1]), .ptw_resp_consumed(client_resp_consumed[1]),
          .ptw_flush(client_flush[1]));
      end
    end
  end
  `include "huma_walk_fetch.svh"

  task automatic tick;
    #1; clk = 1; #1; clk = 0; #1;
  endtask
  task automatic fence;
    refetch = 1; itlb_flush = 1; tick();
    refetch = 0; itlb_flush = 0; #1;
    assert (!ppn_valid && !huma_ipte_v1 && !huma_ipte_v0);
  endtask
  task automatic grant(input logic [3:0] id, input logic [31:0] addr);
    #1; assert (issue_walk_read && walk_read_addr == addr);
    grant_valid = 1; grant_req_id = id; tick(); grant_valid = 0;
  endtask
  task automatic reply(input logic [3:0] id, input logic [31:0] data);
    event_req_id = id; event_valid = 1; event_data = data; tick(); event_valid = 0;
  endtask
  localparam logic [31:0] A1 = {20'habcde, 10'h123, 2'b0};
  localparam logic [31:0] A0 = {20'h87654, 10'h0b2, 2'b0};
  localparam logic [31:0] D1 = {2'b0, 20'h87654, 10'h301};
  localparam logic [31:0] D0 = {2'b0, 20'hf3321, 10'h14b};
  localparam logic [31:0] SUPER = {2'b0, 20'h80400, 10'h04b};

  initial begin
    clk = 0; rst_n = 0; phase0 = 1;
    d_req = 0; d_consume = 0; d_flush = 0;
    itlb_flush = 0; refetch = 0; mmu_req_valid = 0;
    grant_valid = 0; event_valid = 0; wakeup_walk = 0;
    csr_satp = 32'h800abcde; mmu_req_vtag = {10'h123, 10'h0b2};
    tick(); rst_n = 1; mmu_req_valid = 1;
    grant(4'd2, A1);
    reply(4'd1, '0);
    assert (!client_resp_valid[1]);
    wakeup_walk = 1; tick(); wakeup_walk = 0;
    grant(4'd3, A1);
    reply(4'd2, SUPER);
    assert (!client_resp_valid[1]);
    reply(4'd3, D1);
    grant(4'd4, A0);
    reply(4'd4, D0);
    assert (ppn_valid && !page_fault && ppn == 20'hf3321);
    assert (huma_iread == {1'b1,A1,D1,1'b1,A0,D0});
    tick();
    assert (!client_resp_valid[1] && !issue_walk_read);
    assert (huma_iread == {1'b1,A1,D1,1'b1,A0,D0});
    // A pipeline cancel preserves the cached path.
    refetch = 1; tick(); refetch = 0; #1;
    assert (ppn_valid && huma_ipte_d0 == D0);
    fence();
    grant(4'd5, A1); reply(4'd5, SUPER);
    assert (ppn_valid && !page_fault && ppn == 20'h804b2);
    assert (huma_iread == {1'b1,A1,SUPER,65'b0});
    tick();
    mmu_req_vtag[9:0] = 10'h07c; #1;
    assert (ppn_valid && ppn == 20'h8047c && huma_iread == {1'b1,A1,SUPER,65'b0});
    fence();
    // Bad PTE and failed execute permission both preserve the raw word.
    grant(4'd6, A1); reply(4'd6, 32'h04);
    assert (ppn_valid && page_fault && huma_iread == {1'b1,A1,32'h04,65'b0});
    tick();
    grant(4'd7, A1); reply(4'd7, 32'h43);
    assert (ppn_valid && page_fault && huma_iread == {1'b1,A1,32'h43,65'b0});
    tick();
    mmu_req_valid = 0; d_req = 1; grant(4'd8, 32'h1234520c);
    d_req = 0; reply(4'd8, D1);
    grant(4'd9, 32'h8765403c); reply(4'd9, 32'h0);
    assert (client_resp_fault[0] && !client_resp_valid[1]);
    assert (huma_dwalk_response == {1'b1,32'h1234520c,D1,1'b1,32'h8765403c,32'h0});
    d_consume = 1; tick(); d_consume = 0;
    assert (huma_dwalk_response == '0);
    d_req = 1; grant(4'd10, 32'h1234520c); d_req = 0;
    d_flush = 1; reply(4'd10, SUPER);
    assert (!client_resp_valid[0] && huma_dwalk_response == '0);
    $display("PASS: PTW trace, retry, stale IDs, faults, ITLB hit, cancel, fence, megapage and refill");
    $finish;
  end
endmodule
`default_nettype wire
