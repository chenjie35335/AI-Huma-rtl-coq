// Component replay. The cache is populated through its normal store and refill
// inputs. Dispatch, address generation, TLB replies and AXI timing are stimuli.
module huma_retry_tb;
  import ttg_cfg_pkg::*;
  import lp_pkg::*;
  logic clk, rst_n, flush;
  lp_dis_ld_t dis_ld [NDIS];
  lp_agu_ld_t agl [NLD];
  logic [NLD-1:0] dcl_valid, dcl_req_valid, dcl_req_replay, ld_retry_busy, wb_valid, wb_dest_en;
  logic [31:0] dcl_req_id[NLD], dcl_data[NLD], dcl_req_addr[NLD], wb_result[NLD];
  logic [1:0] dcl_replay[NLD], mmu_l_result[NLD];
  logic [30:0] dcl_req_id_o[NLD];
  logic [PRFW-1:0] wb_dest[NLD];
  logic [ROBW-1:0] wb_rob[NLD];
  logic [NLD-1:0] mmu_l_req_valid;
  logic [31:0] mmu_l_req_vaddr[NLD];
  logic [LQW-1:0] mmu_l_req_idx[NLD], o_ldq_alloc_idx[NDIS];
  logic [NDIS-1:0] o_ldq_alloc_valid;
  logic fill, miss0, early, mmio, wrap;
  logic [31:0] new_id;
  integer recycle;
  bit defer_case;
  logic [31:0] fill_addr;
  lp_dis_st_t dis_st [NDIS];
  lp_agu_st_t ags [NST];
  logic [NLD-1:0] wb_defer,wb_flushp;
  logic [ROBW-1:0] bias;
  // Isolate the load write ports, with all other execution units idle.
  logic [NLD-1:0] wr_q;
  logic [PRFW-1:0] dest_q [NLD], rd_addr [2][NLD];
  logic [31:0] data_q [NLD], rd_data [2][NLD];
  logic [PRF_NUM-1:0] reg_wr_en;
  logic [31:0] reg_wr_data [PRF_NUM];
  assign rd_addr='{default:'{default:PRFW'(7)}};
  prf_wb_pipe #(.LANES(NLD)) wpipe(
    .clk,.rst_n,.flush,.bcast_mispred('0),.bcast_br_mask('0),.bcast_clear_mask('0),
    .exe_valid(wb_valid),.exe_dest_en(wb_dest_en),.exe_is_load('1),
    .exe_dest_preg(wb_dest),.exe_result(wb_result),.exe_br_mask('{default:'0}),
    .wb_wen_q(wr_q),.wb_dest_preg_q(dest_q),.wb_result_q(data_q));
  prf_write_arb #(.LANES(NLD)) warb(
    .wb_wen(wr_q),.wb_dest_preg(dest_q),.wb_result(data_q),.reg_wr_en,.reg_wr_data);
  prf_regfile #(.LANES(NLD)) regs(.clk,.rst_n,.reg_wr_en,.reg_wr_data,.rd_addr,.rd_data);
  // A dependent address read during the deferred window. Issue is stimulus.
  logic [31:0] operand, vaddr, first_va;
  logic ag_done;
  prf_bypass #(.WB_LANES(NLD), .FU_NUM(NLD)) bypass(
    .src_en(1'b1),.src_preg(PRFW'(7)),.rf_data(rd_data[0][0]),
    .wb_wen(wr_q),.wb_dest_preg(dest_q),.wb_result(data_q),
    .fu_wen(wb_valid & wb_dest_en),.fu_dest_preg(wb_dest),.fu_result(wb_result),.rdata(operand));
  agu dependent(.en(1'b1),.consume(1'b1),.src1_rdata(operand),.imm(-32'sd128),
    .complete(ag_done),.result(vaddr));
  lp_core pipe(.clk,.rst_n,.rb_flush(flush),.dis_ld,.agl,.dcl_valid,.dcl_req_id,.dcl_data,
    .dcl_replay,.dcl_req_valid,.dcl_req_addr,.dcl_req_id_o,.dcl_req_replay,.ld_retry_busy,
    .wb_valid,.wb_result,.wb_dest,.wb_dest_en,.wb_rob,.o_ldq_alloc_idx,.o_ldq_alloc_valid,
    .mmu_l_req_valid,.mmu_l_req_vaddr,.mmu_l_req_idx,.mmu_l_valid(mmu_l_req_valid),
    .mmu_l_paddr(mmu_l_req_vaddr),.mmu_l_entry(mmu_l_req_idx),.mmu_l_result,
    .fill_valid(fill),.fill_line(fill_addr[31:6]),.mmu_s_valid('0),.dec_mispred(1'b0),
    .dec_clear_mask('0),.dec_br_mask('0),.cm_valid('0),.dcs_valid('0),.st_retry_busy('0),
    .rb_hi_valid('0),.rb_head_valid('0),.periph_is_mmio('0),.periph_ready('0),
    .dis_st,.sdw('{default:'0}),.ags,.wb_defer,.wb_flushp);
  logic ldv[NLD], rep[NLD], ret[NLD], busy[NLD];
  logic [31:0] ids[NLD];
  for(genvar i=0;i<NLD;i++) begin
    assign ldv[i]=dcl_req_valid[i];
    assign rep[i]=dcl_req_replay[i];
    assign ids[i]={1'b0,dcl_req_id_o[i]};
    assign dcl_valid[i]=ret[i];
    assign ld_retry_busy[i]=busy[i];
    assign mmu_l_result[i]=miss0 && i==0 ? MMU_MISS : MMU_HIT;
  end
  logic stv[NST], ack, resp, wrack, wrresp, req, ready, wr;
  logic [31:0] sta[NST], stdat[NST], reqaddr;
  logic [3:0] strb[NST];
  logic [2:0] rid;
  logic [7:0] id;
  dcache cache(.clk,.rst_n,.cpu_phase0(1'b1),.ld_req_valid(ldv),.ld_req_addr(dcl_req_addr),
    .ld_req_id(ids),.ld_req_replay(rep),.ld_resp_valid(ret),.ld_resp_data(dcl_data),
    .ld_resp_id(dcl_req_id),.ld_resp_replay(dcl_replay),.ld_retry_busy(busy),.icache_req(3'd4),
    .st_req_valid(stv),.st_req_addr(sta),.st_req_data(stdat),.st_req_strb(strb),
    .st_req_id('{default:'0}),.st_req_l2('{default:'0}),
    .mshr_req_valid(req),.mshr_req_addr(reqaddr),.mshr_req_id(rid),
    .mshr_req_accepted(ack),.mshr_req_accepted_id(id),.mshr_resp_valid(resp),
    .mshr_resp_id(id),.mshr_resp_data('{default:'0}),.mshr_resp_ready(ready),
    .wb_req_accepted(wrack),.wb_resp_valid(wrresp),.wb_req_valid(wr),
    .mshr_fill(fill),.mshr_fill_addr(fill_addr));
  task automatic tick;
    #2; clk=1; #2; clk=0; #2;
  endtask
  task automatic populate(input logic [31:0] a, input bit hold);
    sta[0]=a; stdat[0]=a; strb[0]=15; stv[0]=1; tick(); stv[0]=0;
    for(int n=0;n<8 && !req;n++) tick();
    if(!req || reqaddr!=a) $fatal(1,"expected request %h, saw %b %h",a,req,reqaddr);
    id={5'b0,rid};tick();ack=1;tick();ack=0;tick();
    if(!hold) begin
      resp=1; #1; if(!ready) $fatal(1,"MSHR busy valid=%h issued=%h id=%h",cache.u_mshr.valid_q,cache.u_mshr.issued_q,id);
      tick();resp=0;tick();tick();
    end
  endtask
  task automatic dispatch_loads;
    for(int n=0;n<6;n++) begin
      if(!o_ldq_alloc_valid[n] || o_ldq_alloc_idx[n]!=6'(n)) $fatal(1,"alloc %d",n);
      dis_ld[n].v=1; dis_ld[n].ldq=6'(n); dis_ld[n].rob_idx=ROBW'(n)+bias;
    end
    tick(); dis_ld='{default:'0}; tick(); tick();
  endtask
  task automatic issue(input int port,input int q,input logic [31:0] a);
    agl[port].v=1; agl[port].ldq=6'(q); agl[port].rob_idx=ROBW'(q)+bias;
    agl[port].func3=2; agl[port].vaddr=a; agl[port].dest=PRFW'(q+2);
  endtask
  initial begin
    wrap=$test$plusargs("wrap");
    defer_case=$test$plusargs("defer");
    recycle=wrap ? 14 : 0;
    new_id=wrap ? 32'h85 : 32'h105;
    early=$test$plusargs("early");
    mmio=$test$plusargs("mmio");
    $display("AXI early=%b first port MMIO=%b",early,mmio);
    ags='{default:'0};dis_st='{default:'0};bias=0;clk=0;rst_n=0;flush=0;miss0=0;resp=0;ack=0;wrack=0;wrresp=0;
    stv='{default:0};dis_ld='{default:'0};agl='{default:'0};
    tick(); tick(); rst_n=1;tick();
    populate('h80000400,0);populate('h80000040,0);
    for(int j=1;j<=12 && rst_n;j++) begin
      populate('h80000000+j*'h4000,0);
      if(j==5) begin if(!wr) $fatal(1,"no eviction");wrack=1;tick();wrack=0;end
    end
    if(cache.wb_free!=0) $fatal(1,"WB space %d",cache.wb_free);
    populate('h80000000,1);
    dispatch_loads();
    issue(0,5,'h80000400);resp=1;#1;
    if(!ready || !ldv[0] || ids[0]!='h85) $fatal(1,"old load");
    $display("old id=%h address=%h",ids[0],dcl_req_addr[0]);
    tick();resp=0;agl='{default:'0};flush=1;tick();flush=0;
    for(int t=0;t<18;t++) begin
      wrresp=early && t==0; #1;
      if(!early && (!cache.u_s1.fill_hold || !cache.retry_issue[0] || cache.wb_free!=0))
        $fatal(1,"retry did not persist");
      if(early && t==1 && (!ret[0] || dcl_req_id[0]!='h85 || wb_valid!=0))
        $fatal(1,"stale request should have returned to an empty LDQ");
      if(wb_valid!=0) $fatal(1,"unexpected writeback after flush");
      tick(); wrresp=0;
    end
    // Four-bit epoch. Each intervening allocation advances it once.
    // Final allocation and launch contribute the other two increments.
    repeat(recycle) begin
      dispatch_loads();
      if(!early && (!cache.u_s1.fill_hold || !cache.retry_issue[0] || cache.wb_free!=0))
        $fatal(1,"old request lost while recycling LDQ");
      if(wb_valid!=0 || dcl_req_valid!=0) $fatal(1,"unexpected intermediate access");
      flush=1;tick();flush=0;
      repeat(18) tick();
    end
    // In the deferred case the new loads can speculate past one older store.
    if(defer_case) begin
      bias=1;
      dis_st[0].v=1; dis_st[0].rob_idx=0; dis_st[0].func3=2;
      tick(); dis_st='{default:'0};
    end
    dispatch_loads();
    agl[1].snap_idx=SQW'(bias); agl[0].snap_idx=SQW'(bias);
    issue(0,0,mmio ? 'h10000000 : 'h80001000);
    issue(1,5,'h80000040);miss0=!mmio;wrresp=!early;#1;
    if(ldv[0] || !ldv[1] || ids[1]!=new_id) $fatal(1,"new load");
    $display("new id=%h address=%h",ids[1],dcl_req_addr[1]);
    tick();agl='{default:'0};wrresp=0;miss0=0;#1;
    $display("responses=%b id=%h %h data=%h %h",dcl_valid,dcl_req_id[0],dcl_req_id[1],dcl_data[0],dcl_data[1]);
    if(!ret[1] || dcl_req_id[1]!=new_id || dcl_data[1]!='h80000040 || ret[0]==early)
      $fatal(1,"wrong response ports");
    if(!early && (dcl_req_id[0]!='h85 || dcl_data[0]!='h80000400)) $fatal(1,"old response missing");
    tick();#1;
    $display("wb=%b enabled=%b dest=%d %d rob=%d %d data=%h %h",wb_valid,wb_dest_en,wb_dest[0],wb_dest[1],wb_rob[0],wb_rob[1],wb_result[0],wb_result[1]);
    if(early) begin
      if(wb_valid!=2 || wb_dest_en!=2 || wb_dest[1]!=7 || wb_rob[1]!=5+bias || wb_result[1]!='h80000040)
        $fatal(1,"expected only the new load");
    end else if(wb_valid[1:0]!=3 || wb_dest_en[1:0]!=3 || wb_dest[0]!=7 || wb_dest[1]!=7 ||
       wb_rob[0]!=5+bias || wb_rob[1]!=5+bias || wb_result[0]!='h80000400 || wb_result[1]!='h80000040)
      $fatal(1,"expected local double writeback");
    if(defer_case) begin
      $display("deferral=%b spec=%b unknown=%b stqhead=%d stqcount=%d",wb_defer,pipe.ldq_q[5].spec,pipe.unk_any,pipe.head_q,pipe.count_q);
      if(!wb_defer[1] || (!early && !wb_defer[0])) $fatal(1,"no deferred first write");
      tick(); repeat(4) begin
        if(wb_valid!=0) $fatal(1,"intervening write");
        tick();
      end
      $display("PRF[7] while deferred = %h",rd_data[0][0]);
      if(rd_data[0][0]!=(early ? 32'h80000040 : 32'h80000440))
        $fatal(1,"unexpected intermediate register value");
      first_va=vaddr;
      if(!ag_done || operand!=rd_data[0][0] ||
         first_va!=(early ? 32'h7fffffc0 : 32'h800003c0)) $fatal(1,"wrong first AGU read");
      // Resolve the unknown store to a non-overlapping address.
      ags[0].v=1;ags[0].rob_idx=0;ags[0].stq=0;ags[0].vaddr='h80000100;ags[0].func3=2; tick();
      ags='{default:'0};
      for(int t=0;t<7 && rst_n;t++) begin
        #1;
        for(int k=0;k<NLD;k++) if(wb_valid[k] && wb_rob[k]==6) begin
          $display("second write: rob=%d dest=%d data=%h deferred=%b flush=%b",wb_rob[k],wb_dest[k],wb_result[k],wb_defer[k],wb_flushp[k]);
          if(wb_defer[k] || wb_flushp[k] || wb_dest[k]!=7 || !wb_dest_en[k] || wb_result[k]!='h80000040) $fatal(1,"wrong final write");
          tick(); tick();
          $display("PRF[7] after completion = %h",rd_data[0][0]);
          if(rd_data[0][0]!=32'h80000040) $fatal(1,"unexpected final register value");
          $display("AGU intermediate=%h final=%h early=%b wrap=%b mmio=%b",first_va,vaddr,early,wrap,mmio);
          if(!ag_done || operand!=rd_data[0][0] || vaddr!=32'h7fffffc0 ||
            ((first_va[31:12]==vaddr[31:12])!=early)) $fatal(1,"unexpected VPN comparison");
          $finish;
        end
        tick();
      end
      $fatal(1,"no final write");
    end
    $finish;
  end
endmodule
