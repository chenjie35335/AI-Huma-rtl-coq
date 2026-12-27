// Exercise the DCache write buffer and mem_axi through the LLC and the DDR pins.
// The testbench injects DCache evictions and read requests, not internal state.
`default_nettype none
module huma_wb_hold_tb;
  logic clk=0, rst_n=0, push, accepted, returned, wr;
  logic [25:0] addr, head;
  logic [511:0] payload;
  logic [31:0] data [16];
  logic [3:0] free;
  logic bvalid, bready, awvalid, wvalid, wlast;
  logic [5:0] awid, bid;
  logic [31:0] awaddr;
  logic rd, acc, rvalid;
  logic [31:0] readaddr;
  logic [3:0] racc, rresp;
  int cycle=0, acks=0, replies=0, reads=0, beats=0, sends=0;
  for (genvar i=0;i<16;i++) assign data[i]=payload[i*32+:32];
  dcache_wb wb(.clk,.rst_n,.ax_req_accepted(accepted),.ax_resp_valid(returned),
    .byp_en('0),.byp_line('{default:0}),.byp_word('{default:0}),
    .mrg_en('0),.mrg_line('{default:0}),.mrg_word('{default:0}),.mrg_data('{default:0}),
    .mrg_strb('{default:0}),.mrg_l2('{default:'0}),.push_valid(push),.push_line(addr),
    .push_data('0),.free,.ax_req_valid(wr),.ax_req_line(head),.ax_req_data(payload));
  mem_axi bus(.clk,.rst_n,.phase0(cycle[3:0]==0),.phase_last(cycle[3:0]==15),
    .mem_req_valid(1'b0),.mem_req_addr('0),.mem_req_total_size('0),.mem_req_bypass('0),
    .mem_req_id('0),.mem_resp_ready('1),.pa_rd_valid('0),.pa_wr_valid('0),.pa_rd_addr('0),
    .pa_wr_addr('0),.pa_rd_size('0),.pa_wr_size('0),.pa_wr_wstrb('0),.pa_wr_wdata('0),
    .pa_wr_resp_ready('1),.pa_rd_resp_ready('1),
    .mshr_req_valid(rd),.mshr_req_addr(readaddr),.mshr_req_id(4'd0),.mshr_resp_ready(1'b1),
    .mshr_req_accepted(acc),.mshr_req_accepted_id(racc),.mshr_resp_valid(rvalid),.mshr_resp_id(rresp),
    .wb_req_valid(wr),.wb_req_addr({head,6'd0}),.wb_req_data(data),.wb_req_accepted(accepted),
    .wb_resp_valid(returned),.d_arready('1),.d_rvalid('0),.d_rid('0),.d_rdata('0),
    .d_awready('1),.d_wready('1),.d_bvalid(bvalid),.d_bid(bid),.d_bresp('0),.d_bready(bready),
    .d_awvalid(awvalid),.d_awid(awid),.d_awaddr(awaddr),.d_wvalid(wvalid),.d_wlast(wlast));
  task automatic tick;
    #2;
    if (awvalid) begin bid=awid;sends++; $display("DDR AW cycle=%0d addr=%h",cycle,awaddr);end
    if (wvalid) begin
      if (wlast != (beats==1)) $fatal(1,"unexpected DDR WLAST");
      beats++;
    end
    if (returned) replies++;
    if (accepted) acks++;
    if (rvalid) begin reads++;if(rresp!=0) $fatal(1,"response id");end
    if (cycle>1000) $fatal(1,"timeout");
    clk=1;#2;clk=0;#2;cycle++;
  endtask
  task automatic evict(input logic[31:0] a);
    addr=a[31:6];push=1;#1;if(!wb.push_ok) $fatal(1,"WB push dropped");tick();push=0;
  endtask
  task automatic prime(input logic[31:0] a);
    int before_count;
    before_count=replies;evict(a);
    while(replies==before_count) tick();
  endtask
  task automatic hit(input logic[31:0] a);
    int prior;
    prior=reads;readaddr=a;rd=1;
    while(!acc) tick();
    rd=0;tick();while(reads==prior)tick();
  endtask
  initial begin
    push=0;rd=0;bvalid=0;bid='0;addr='0;readaddr='0;
    repeat(2) tick();rst_n=1;
    // Preload eight lines outside the victim set for the read progress check.
    for(int i=0;i<8;i++) prime(32'h90001000+i*8192);
    // With 4096 sets of 64-byte lines, this stride fills all 16 ways of set 0.
    for(int i=0;i<16;i++) prime(32'h80000000+i*262144);
    // A seventeenth dirty write needs a victim write-back before it commits.
    evict(32'h80400000);
    while(beats<2)tick();
    if(sends!=1 || replies!=24 || acks!=25) $fatal(1,"unexpected forwarding");
    for(int i=0;i<8;i++) begin
      hit(32'h90001000+i*8192);
      if(i<7) evict(32'ha0001000+i*8192);
    end
    $display("before wait cycle=%0d reads=%0d ack=%0d replies=%0d depth=%0d",cycle,reads,acks,replies,wb.count_q);
    if (reads!=8 || replies!=24 || acks!=25 || beats!=2) $fatal(1,"progress mismatch");
    // Keep DDR B low for another sixteen clocks with a full WB.
    repeat(16) begin
      #1;if(free!=0 || wb.count_q!=8 || !wb.send_q || !bus.u_axi.u_llc.u_core.wp_vwait_q[0] || returned || accepted)
        $fatal(1,"unexpected response");
      tick();
    end
    bvalid=1;#1;if(!bready) $fatal(1,"B not ready");
    tick();bvalid=0;
    while(replies==24)tick();
    if (wb.count_q!=7 || replies!=25) $fatal(1,"WB did not pop exactly once");
    $display("PASS cycle=%0d depth=%0d replies=%0d",cycle,wb.count_q,replies);
    $finish;
  end
endmodule
`default_nettype wire
