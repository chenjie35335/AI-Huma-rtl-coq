// Exercise the real rv32-legacy LSU. Only EXU acceptance and the eventual
// retirement slots are supplied by the testbench.
module huma_load_tb;
  import ttg_cfg_pkg::*;
  import lp_pkg::*;
  logic clk, rst_n, rob_bcast_flush, rob_bcast_exception;
  logic [COMMIT_WIDTH-1:0] rob_commit_commit_entry_valid, rob_commit_commit_entry_uop_rob_flag;
  logic [ROBW-1:0] rob_commit_commit_entry_uop_rob_idx [COMMIT_WIDTH];
  logic [4:0] rob_commit_commit_entry_uop_type [COMMIT_WIDTH];
  logic [DECODE_WIDTH-1:0] dis2rob_dis_fire;
  lp_dis_ld_t dis_ld [NDIS];
  lp_dis_st_t dis_st [NDIS];
  lp_std_t sdw [NSD];
  lp_agu_ld_t agl [NLD];
  lp_agu_st_t ags [NST];
  logic [NLD-1:0] mmu_l_valid, dcl_valid, dcl_req_valid, wb_valid, wb_defer;
  logic [LQW-1:0] mmu_l_entry [NLD];
  logic [1:0] mmu_l_result [NLD], dcl_replay [NLD];
  logic [31:0] mmu_l_paddr [NLD], dcl_req_id [NLD], dcl_data [NLD], wb_result [NLD];
  logic [30:0] dcl_req_id_o [NLD];
  logic [ROBW-1:0] wb_rob [NLD];
  logic [NST-1:0] mmu_s_valid;
  logic periph_is_mmio, per_is_mmio, rb_head_valid;
  logic [31:0] periph_rdata, per_addr;
  logic [SQW-1:0] mmu_s_entry [NST];
  logic [1:0] mmu_s_result [NST];
  logic [31:0] mmu_s_paddr [NST];

  if (1) begin : u_back
    wire rob2dis_ready = 1;
    logic [ROBW-1:0] dis2rob_uop_rob_idx [DECODE_WIDTH];
    logic [ISSUE_WIDTH-1:0] exu2rob_entry_valid, exu2rob_entry_uop_rob_defer;
    logic [ROBW-1:0] exu2rob_entry_uop_rob_idx [ISSUE_WIDTH];
    for (genvar i=0;i<DECODE_WIDTH;i++)
      assign dis2rob_uop_rob_idx[i] = dis_ld[i].rob_idx;
    for (genvar p=0;p<NLD;p++) begin
      assign exu2rob_entry_valid[IQ_LD_PORT_BASE+p] = wb_valid[p];
      assign exu2rob_entry_uop_rob_defer[IQ_LD_PORT_BASE+p] = wb_defer[p];
      assign exu2rob_entry_uop_rob_idx[IQ_LD_PORT_BASE+p] = wb_rob[p];
    end
    if (1) begin : u_lsu
      if (1) begin : g_pipe
        if (1) begin : u_pipe
          lp_core u_core (.clk, .rst_n, .dis_ld, .dis_st, .sdw, .agl, .ags,
            .mmu_l_valid, .mmu_l_entry, .mmu_l_result, .mmu_l_paddr,
            .mmu_s_valid, .mmu_s_entry, .mmu_s_result, .mmu_s_paddr,
            .dcl_valid, .dcl_req_id, .dcl_replay, .dcl_data, .dcl_req_valid, .dcl_req_id_o,
            .wb_valid, .wb_defer, .wb_rob, .wb_result, .rb_flush(rob_bcast_flush),
            .cm_valid('0), .dec_mispred('0), .dec_clear_mask('0), .dec_br_mask('0),
            .ld_retry_busy('0), .st_retry_busy('0), .dcs_valid('0), .fill_valid('0),
            .rb_hi_valid('0), .rb_head_valid, .rb_head_rob_idx(7'd127),
            .periph_is_mmio, .periph_rdata, .periph_ready(1'b1), .per_is_mmio, .per_addr);
        end
      end
    end
  end
  `include "huma_load.svh"

  task automatic tick;
    #2; clk=1; #2; clk=0; #2;
  endtask

  initial begin
    periph_is_mmio=0; rb_head_valid=0; periph_rdata=0;
    clk=0; rst_n=0; rob_bcast_flush=0; rob_bcast_exception=0;
    dis2rob_dis_fire=0; rob_commit_commit_entry_valid=0;
    mmu_l_valid=0; mmu_s_valid=0; dcl_valid=0;
    foreach (dis_ld[i]) dis_ld[i]='0;
    foreach (dis_st[i]) dis_st[i]='0;
    foreach (sdw[i]) sdw[i]='0;
    foreach (agl[i]) agl[i]='0;
    foreach (ags[i]) ags[i]='0;
    foreach (dcl_replay[i]) dcl_replay[i]='0;
    tick(); tick(); rst_n=1;
    // Two ROB tags across wrap, two virtual pages, same accepted cycle.
    for (int i=0;i<2;i++) begin
      dis_ld[i].v=1; dis_ld[i].ldq=LQW'(i);
      dis_ld[i].rob_idx=i==0 ? 7'd127 : 7'd0;
      dis_ld[i].rob_flag=i!=0; dis2rob_dis_fire[i]=1;
      rob_commit_commit_entry_uop_rob_idx[i]=dis_ld[i].rob_idx;
      rob_commit_commit_entry_uop_rob_flag[i]=dis_ld[i].rob_flag;
      rob_commit_commit_entry_uop_type[i]=dis_pkg::INST_LOAD;
    end
    tick(); dis2rob_dis_fire=0;
    for (int i=0;i<2;i++) begin
      dis_ld[i].v=0;
      agl[i].v=1; agl[i].ldq=LQW'(i); agl[i].rob_idx=dis_ld[i].rob_idx;
      agl[i].rob_flag=dis_ld[i].rob_flag;
      agl[i].func3=i==0 ? 3'd0 : 3'd5;
      agl[i].vaddr=i==0 ? 32'h4000_0003 : 32'h4000_1002;
      mmu_l_valid[i]=1; mmu_l_entry[i]=LQW'(i); mmu_l_result[i]=MMU_HIT;
      mmu_l_paddr[i]=i==0 ? 32'h8000_0003 : 32'h9000_0002;
    end
    #1; assert(dcl_req_valid==4'b0011);
    // Return out of order on unrelated ports. A stale epoch is ignored.
    dcl_req_id[2]={1'b0,dcl_req_id_o[1]};
    dcl_req_id[3]={1'b0,dcl_req_id_o[0]} ^ 32'h40;
    tick(); agl[0].v=0; agl[1].v=0; mmu_l_valid=0;
    dcl_valid=4'b1100; dcl_data[2]=32'hfedc_ba98; dcl_data[3]=32'hdead_beef;
    tick(); assert(wb_valid==4'b0100 && wb_result[2]==32'h0000_fedc);
    dcl_valid=4'b1000; dcl_req_id[3]^=32'h40; dcl_data[3]=32'h80ff_1234;
    tick(); assert(wb_valid==4'b1000 && wb_result[3]==32'hffff_ff80);
    dcl_valid=0; tick(); tick();
    rob_commit_commit_entry_valid=8'h03; #1;
    assert(huma_load_valid==8'h03 && huma_load_ready[1:0]==2'b11);
    assert(huma_load_addr[0]==32'h4000_0003 && huma_load_paddr[0]==32'h8000_0003);
    assert(huma_load_addr[1]==32'h4000_1002 && huma_load_paddr[1]==32'h9000_0002);
    assert(huma_load_width[0]==8 && huma_load_data[0]==32'h80ff_1234);
    assert(huma_load_width[1]==16 && huma_load_data[1]==32'hfedc_ba98);
    rob_bcast_exception=1; #1; assert(huma_load_valid==0);
    rob_bcast_exception=0; rob_commit_commit_entry_valid=0;
    dis2rob_dis_fire=8'h01; tick(); assert(!huma_load_ready[0]);
    // An MMIO response is already right justified. With the FM cut the
    // LSU can report it through WBP on the very same edge.
    dis_ld[0].v=1; tick(); dis_ld[0].v=0; dis2rob_dis_fire=0;
    rb_head_valid=1; agl[0].v=1; agl[0].vaddr=32'h4000_0001;
    mmu_l_valid=1; mmu_l_paddr[0]=32'h1000_0001;
    tick(); mmu_l_valid=0; agl[0].v=0; tick();
    assert(per_is_mmio && per_addr==32'h1000_0001);
    tick(); periph_is_mmio=1; periph_rdata=32'hffff_ffaa;
    #1; assert(wb_valid[0] && wb_result[0]==32'hffff_ffaa);
    tick(); periph_is_mmio=0; rb_head_valid=0;
    rob_commit_commit_entry_valid=1; #1;
    assert(huma_load_valid[0] && huma_load_ready[0] && huma_load_width[0]==8);
    assert(huma_load_data[0][15:8]==8'haa && huma_load_paddr[0]==32'h1000_0001);
    // Store-to-load forwarding, with STD at STA time, at the parking
    // decision, or one cycle later. The selected byte is at offset 2.
    rob_commit_commit_entry_valid=0;
    for (int delay=0;delay<3;delay++) begin
      rst_n=0; tick(); tick(); rst_n=1;
      dis_st[0].v=1; dis_st[0].rob_idx=7'd126; dis_st[0].func3=2;
      dis_st[0].rob_flag=0; dis_ld[0].v=1; dis2rob_dis_fire=1;
      tick(); dis_st[0].v=0; dis_ld[0].v=0; dis2rob_dis_fire=0;
      ags[0].v=1; ags[0].rob_idx=7'd126; ags[0].func3=2;
      ags[0].vaddr=32'h4000_0000; mmu_s_valid=1; mmu_s_entry[0]=0;
      mmu_s_paddr[0]=32'h8000_0000; mmu_s_result[0]=MMU_HIT;
      sdw[0].v=delay==0; sdw[0].rob_idx=7'd126; sdw[0].data=32'h01cd_4567;
      tick(); ags[0].v=0; mmu_s_valid=0; sdw[0].v=0;
      agl[0].v=1; agl[0].snap_idx=1; agl[0].vaddr=32'h4000_0002;
      mmu_l_valid=1; mmu_l_paddr[0]=32'h8000_0002;
      #1; assert(!dcl_req_valid[0]);
      tick(); agl[0].v=0; mmu_l_valid=0; sdw[0].v=delay==1;
      tick(); sdw[0].v=delay==2;
      if (delay==2) begin tick(); sdw[0].v=0; end
      assert(wb_valid[0] && wb_result[0]==32'hffff_ffcd);
      tick(); rob_commit_commit_entry_valid=1; #1;
      assert(huma_load_valid[0] && huma_load_ready[0] && huma_load_width[0]==8);
      assert(huma_load_data[0][23:16]==8'hcd && huma_load_paddr[0]==32'h8000_0002);
      rob_commit_commit_entry_valid=0;
    end
    $display("Huma load monitor: PASS");
    $finish;
  end
endmodule
