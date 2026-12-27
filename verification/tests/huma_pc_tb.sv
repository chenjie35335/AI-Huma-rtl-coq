// Actual BRU, compact ROB and back-end redirect mux. Stimuli stand in for
// dispatch, the FTQ PC responses, CSR targets and write-back arbitration.
module huma_pc_tb import ttg_cfg_pkg::*; import rob_pkg::*; ();
  logic clk, rst_n, irq, branch_complete;
  logic [7:0] issue, rob_commit_commit_entry_valid;
  logic [31:0] ftq_commit_info_resp_pc [8];
  logic ftq_commit_info_resp_is_rvc [8];
  logic [4:0] rob_commit_commit_entry_uop_type [8];
  logic [6:0] rob_commit_commit_entry_uop_rob_idx [8];
  logic [31:0] out_commit_entry_uop_diag_val [8], diag [8];
  logic [31:0] bru_pc, bru_imm, bru_out, out_redirect_pc, rob_pc;
  logic rob_bcast_flush, mret, sret, exc;
  rob_entry_t in_uop [8], retired [8];
  rob_wb_t wb [ISSUE_WIDTH];

  bru branch (.en(1'b1), .consume(1'b1), .op(UOP_JUMP), .func3(3'b0),
      .src1_en(1'b0), .src1_rdata(0), .src2_rdata(0), .pc(bru_pc), .imm(bru_imm),
      .ftq_pred_taken(1'b0), .ftq_is_rvc(1'b0), .ftq_next_pc(0), .diag_val(bru_out));
  always_comb begin
    for (int p = 0; p < ISSUE_WIDTH; p++) wb[p] = '0;
    wb[IQ_BR_PORT_BASE].valid = branch_complete;
    wb[IQ_BR_PORT_BASE].op = UOP_JUMP;
    wb[IQ_BR_PORT_BASE].rob_idx = 7'd7;
    wb[IQ_BR_PORT_BASE].diag_val = bru_out;
  end
  if (1) begin : u_back
    if (1) begin : u_rob
      if (1) begin : g_cpt
        rob_core_cpt u_core (
          .clk, .rst_n, .dec_mispred('0), .dec_redirect_rob_idx('0),
          .interrupt_req(irq), .committed_store_pending('0), .front_stall('0),
          .bpu_upd_free('1), .bpu_tq_free('1), .ftq_resp_pc(ftq_commit_info_resp_pc[0]),
          .dis_fire(issue), .dis_uop(in_uop), .wb,
          .commit_valid(rob_commit_commit_entry_valid), .commit_uop(retired),
          .bcast_flush(rob_bcast_flush), .bcast_exception(exc), .bcast_pc(rob_pc),
          .bcast_mret(mret), .bcast_sret(sret));
      end
    end
  end
  for (genvar k = 0; k < 8; k++) begin
    assign rob_commit_commit_entry_uop_type[k] = retired[k].itype;
    assign rob_commit_commit_entry_uop_rob_idx[k] = retired[k].rob_idx;
    assign diag[k] = retired[k].diag_val;
    assign ftq_commit_info_resp_is_rvc[k] = 1'b0;
  end
  back_top_glue glue (.rob_bcast_flush, .rob_bcast_mret(mret), .rob_bcast_sret(sret),
      .rob_bcast_exception(exc), .rob_bcast_pc(rob_pc), .rob_bcast_is_rvc('0),
      .csr2front_epc(32'h4000), .csr2front_trap_pc(32'h8000),
      .br_latch_redirect_pc(32'hdeadbeef), .rob_commit_commit_entry_uop_diag_val(diag),
      .rob_commit_commit_entry_valid, .out_redirect_pc, .out_commit_entry_uop_diag_val);
  `include "huma_pc.svh"

  task automatic tick;
    #1 clk = 1; #1 clk = 0; #1;
  endtask
  initial begin
    clk = 0; rst_n = 0; irq = 0; issue = 0; branch_complete = 0;
    bru_pc = 32'h101c; bru_imm = 32'h10;
    for (int k = 0; k < 8; k++) begin
      ftq_commit_info_resp_pc[k] = 32'h1000 + 4*k;
      in_uop[k] = '0;
      in_uop[k].itype = 5'd3;
      in_uop[k].rob_idx = 7'(k);
      in_uop[k].diag_val = 32'h13 + (k << 20);
    end
    tick();
    rst_n = 1;
    in_uop[7].itype = ITYPE_JAL;
    in_uop[7].diag_val = 32'h0100006f;
    in_uop[7].pend_mask = CPLT_G1;
    issue = '1;
    tick();
    assert (huma_valid == 8'h7f && huma_inst[6] == 32'h00600013);
    // Complete the jump and enqueue a full group behind it. The next
    // commit window starts in bank 7 and crosses a line boundary.
    for (int k = 0; k < 8; k++) in_uop[k].rob_idx = 7'(k+8);
    in_uop[7].itype = ITYPE_JALR;
    in_uop[7].diag_val = 32'h00008067;
    branch_complete = 1;
    tick();
    issue = 0; branch_complete = 0;
    ftq_commit_info_resp_pc[0] = 32'h101c;
    for (int k = 1; k < 8; k++) ftq_commit_info_resp_pc[k] = 32'h1028 + k*4;
    #1;
    assert (huma_valid == 8'hff && huma_inst[0] == 32'h0100006f && huma_npc[0] == 32'h102c);
    assert (huma_inst[1] == 32'h13 && huma_npc[7] == 32'h1048);
    tick();
    ftq_commit_info_resp_pc[0] = 32'h1048;
    assert (huma_valid == 0);
    tick();
    irq = 1;
    #1;
    assert (huma_valid == 1 && huma_inst[0] == 32'h00008067 && huma_npc[0] == 32'h8000 && exc);
    tick();
    irq = 0;
    issue = 1;
    in_uop[0].rob_idx = 0;
    in_uop[0].itype = ITYPE_MRET;
    in_uop[0].diag_val = 32'h30200073;
    ftq_commit_info_resp_pc[0] = 32'h8000;
    tick();
    issue = 0;
    assert (huma_valid == 1 && huma_inst[0] == 32'h30200073 && huma_npc[0] == 32'h4000);
    tick();
    // Confirm the BRU target of the local counterexample, independent of
    // the reference's trap check. No exception is signaled by the BRU.
    bru_pc = 32'h80000000; bru_imm = 2;
    #1;
    assert (bru_out == 32'h80000002);
    $display("huma_pc: compact rotation, branch, bubble, IRQ, MRET and BRU bit 1 passed");
    $finish;
  end
endmodule
