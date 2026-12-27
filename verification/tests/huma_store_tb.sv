// Real staged LSU and per-slot monitor. Supply the dispatch, STD/STA,
// DTLB and ROB boundaries, then check the later merged DCache request.
module huma_store_tb;
  import ttg_cfg_pkg::*;
  import lp_pkg::*;
  logic clk, rst_n, rob_bcast_flush;
  logic [COMMIT_WIDTH-1:0] rob_commit_commit_entry_valid, rob_commit_commit_entry_uop_rob_flag;
  logic [ROBW-1:0] rob_commit_commit_entry_uop_rob_idx [COMMIT_WIDTH];
  logic [SQW-1:0] rob_commit_commit_entry_uop_stq_idx [COMMIT_WIDTH];
  logic [4:0] rob_commit_commit_entry_uop_type [COMMIT_WIDTH];
  lp_dis_ld_t dis_ld [NDIS];
  lp_dis_st_t dis_st [NDIS];
  lp_std_t sdw [NSD];
  lp_agu_ld_t agl [NLD];
  lp_agu_st_t ags [NST];
  logic [NST-1:0] mmu_s_valid, dcs_req_valid;
  logic [SQW-1:0] mmu_s_entry [NST];
  logic [1:0] mmu_s_result [NST];
  logic [31:0] mmu_s_paddr [NST], dcs_req_addr [NST], dcs_req_data [NST];
  logic [DST_STRB_W-1:0] dcs_req_strb [NST];
  logic [DST_L2_W-1:0] dcs_req_l2 [NST];

  if (1) begin : u_back
    if (1) begin : u_lsu
      if (1) begin : g_pipe
        if (1) begin : u_pipe
          lp_core u_core (.clk, .rst_n, .dis_ld, .dis_st, .sdw, .agl, .ags,
            .mmu_s_valid, .mmu_s_entry, .mmu_s_result, .mmu_s_paddr,
            .dcs_req_valid, .dcs_req_addr, .dcs_req_data, .dcs_req_strb, .dcs_req_l2,
            .mmu_l_valid('0), .dcl_valid('0), .rb_flush(rob_bcast_flush),
            .cm_valid(rob_commit_commit_entry_valid), .cm_type(rob_commit_commit_entry_uop_type),
            .cm_stq_idx(rob_commit_commit_entry_uop_stq_idx),
            .dec_mispred('0), .dec_clear_mask('0), .dec_br_mask('0),
            .ld_retry_busy('0), .st_retry_busy('0), .dcs_valid('0), .fill_valid('0),
            .rb_hi_valid('0), .rb_head_valid('0), .periph_is_mmio('0), .periph_ready('0));
        end
      end
    end
  end
  `include "huma_store.svh"

  task automatic tick;
    #2; clk=1; #2; clk=0; #2;
  endtask

  // Actual CheckerWithAction child. Verilator ties omitted ports to
  // zero, corresponding to bare M-mode with no pending interrupts.
  logic [31:0] insn, base, operand, ref_pa, ref_data, ref_cause, ref_tval;
  logic [5:0] ref_width;
  logic ref_valid, ref_exception;
  RiscvTrans ref_model(
    .io_valid(1'b1), .io_now_privilege_mode(2'd3), .io_now_pc(32'h8000_1000),
    .io_fetch_0_data(insn[15:0]), .io_fetch_1_data(insn[31:16]),
    .io_now_reg_1(base), .io_now_reg_2(operand),
    .io_mem_write_valid(ref_valid), .io_mem_write_addr(ref_pa),
    .io_mem_write_memWidth(ref_width), .io_mem_write_data(ref_data),
    .io_commit_exception(ref_exception), .io_next_privilege_csr_mcause(ref_cause),
    .io_next_privilege_csr_mtval(ref_tval));

  task automatic test_lane(input logic [2:0] f, input logic [1:0] off, input logic aligned);
    rst_n=0; rob_commit_commit_entry_valid=0;
    tick(); tick(); rst_n=1;
    base=32'h8000_2000; operand=32'hfedc_98ba;
    insn={7'b0,5'd2,5'd1,f,3'd0,off,7'h23}; // S* x2,off(x1)
    dis_st[0].v=1; dis_st[0].func3=f;
    tick(); dis_st[0].v=0;
    ags[0].v=1; ags[0].func3=f; ags[0].vaddr=base+32'(off);
    mmu_s_valid[0]=1; mmu_s_paddr[0]=ags[0].vaddr;
    sdw[0].v=1; sdw[0].data=operand; sdw[0].rob_flag=1;
    tick(); ags[0].v=0; mmu_s_valid=0; sdw[0].v=0;
    tick(); tick();
    rob_commit_commit_entry_valid=8'h02; #1;
    assert(huma_store_valid[1] && huma_store_ready[1]);
    if (aligned) begin
      assert(ref_valid && !ref_exception);
      assert(ref_pa==huma_store_addr[1] && ref_width==huma_store_width[1]);
      assert(((ref_data ^ huma_store_data[1]) & huma_store_mask[1])==0);
      assert(huma_store_full_strb[1]==(((5'd1 << (ref_width/8))-1) << off));
      assert(huma_store_aligned_data[1]==(ref_data << (8*off)));
    end else begin
      // Deliberate negative test under a supplied normal ROB commit.
      assert(ref_exception && !ref_valid && ref_cause==6);
      assert(ref_tval==base+32'(off) && ref_tval==huma_store_vaddr[1]);
      assert(huma_store_width[1]==(6'd8 << f));
      $display("Misaligned %0d-bit store at %h, normal ROB input, LSU accepted, reference traps cause=%0d", huma_store_width[1], ref_tval, ref_cause);
    end
  endtask

  initial begin
    clk=0; rst_n=0; rob_bcast_flush=0; rob_commit_commit_entry_valid=0;
    mmu_s_valid=0;
    foreach (dis_ld[i]) dis_ld[i]='0;
    foreach (dis_st[i]) dis_st[i]='0;
    foreach (sdw[i]) sdw[i]='0;
    foreach (agl[i]) agl[i]='0;
    foreach (ags[i]) ags[i]='0;
    tick(); tick(); rst_n=1;
    for (int i=0;i<2;i++) begin
      dis_st[i].v=1; dis_st[i].func3=3'(i);
      dis_st[i].rob_idx=7'(1+i*4);
      dis_st[i].rob_flag=1;
      rob_commit_commit_entry_uop_rob_idx[1+i*4]=dis_st[i].rob_idx;
      rob_commit_commit_entry_uop_rob_flag[1+i*4]=1;
      rob_commit_commit_entry_uop_stq_idx[1+i*4]=SQW'(i);
      rob_commit_commit_entry_uop_type[1+i*4]=lsu_pkg::INST_STORE;
    end
    tick();
    for (int i=0;i<2;i++) begin
      dis_st[i].v=0;
      ags[i].v=1; ags[i].stq=SQW'(i); ags[i].rob_idx=dis_st[i].rob_idx;
      ags[i].rob_flag=1; ags[i].func3=dis_st[i].func3;
      ags[i].vaddr=i==0 ? 32'h4000_0003 : 32'h4000_0006;
      mmu_s_valid[i]=1; mmu_s_entry[i]=SQW'(i); mmu_s_result[i]=MMU_HIT;
      mmu_s_paddr[i]=i==0 ? 32'h8000_0003 : 32'h8000_0006;
      sdw[i].v=1; sdw[i].stq=SQW'(i); sdw[i].rob_idx=dis_st[i].rob_idx;
      sdw[i].rob_flag=1; sdw[i].data=i==0 ? 32'h1234_5678 : 32'habcd_9876;
    end
    tick(); mmu_s_valid=0;
    foreach (ags[i]) ags[i].v=0;
    // A late reply with a stale wrap flag must not overwrite either data.
    foreach (sdw[i]) begin sdw[i].rob_flag=0; sdw[i].data='1; end
    tick(); foreach (sdw[i]) sdw[i].v=0;
    tick(); tick();
    // Probe a blocked prefix and flush combinationally before normal commit.
    rob_commit_commit_entry_valid=8'h20; #1; assert(huma_store_valid==0);
    rob_commit_commit_entry_valid=8'h22; rob_bcast_flush=1; #1; assert(huma_store_valid==0);
    rob_bcast_flush=0; #1;
    assert(huma_store_valid==8'h22 && huma_store_ready[1] && huma_store_ready[5]);
    assert(huma_store_vaddr[1]==32'h4000_0003 && huma_store_addr[1]==32'h8000_0003);
    assert(huma_store_vaddr[5]==32'h4000_0006 && huma_store_addr[5]==32'h8000_0006);
    assert(huma_store_width[1]==8 && huma_store_data[1]==32'h1234_5678 && huma_store_mask[1]==255);
    assert(huma_store_width[5]==16 && huma_store_data[5]==32'habcd_9876 && huma_store_mask[5]==65535);
    assert(huma_store_strb[1]==8 && huma_store_aligned_data[1]==32'h7800_0000);
    assert(huma_store_strb[5]==12 && huma_store_aligned_data[5]==32'h9876_0000);
    assert(!(|dcs_req_valid));
    tick(); rob_commit_commit_entry_valid=0;
    repeat (8) begin
      tick();
      if (dcs_req_valid[0]) begin
        assert(dcs_req_addr[0]==32'h8000_0003 && dcs_req_data[0]==32'h7800_0000);
        assert(dcs_req_strb[0]==5'b01000 && dcs_req_l2[0]=={4'hc,4'h1,32'h9876_0000});
        for (int i=0;i<4;i++) test_lane(0,2'(i),1);
        test_lane(1,0,1); test_lane(1,2,1); test_lane(2,0,1);
        test_lane(1,1,0); test_lane(1,3,0);
        for (int i=1;i<4;i++) test_lane(2,2'(i),0);
        $display("Huma store monitor: PASS");
        $finish;
        break;
      end
    end
    if (ref_cause!=6) $fatal(1,"missing committed DCache request");
  end
endmodule
