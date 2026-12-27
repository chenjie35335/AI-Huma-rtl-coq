// Local check of the monitor with the actual rv32-legacy INT RAT and PRF.
module huma_gpr_tb import ttg_cfg_pkg::*; import ren_pkg::*; ();
  logic clk, rst_n, irq;
  logic [7:0] valid, pf, reclaim;
  logic [4:0] typ [8];
  areg_t rd_in [8];
  preg_t tag_in [8];
  logic [PRF_NUM-1:0] en;
  logic [31:0] data [PRF_NUM];
  areg_t unused_a [1];
  preg_t unused_p [1], unused_read [2][1];
  if (1) begin : u_back
    if (1) begin : u_ren
      if (1) begin : u_core
        ren_commit_filter u_cf (
          .commit_valid(valid), .commit_dest_en('1), .commit_page_fault_inst('0),
          .commit_page_fault_load(pf), .commit_page_fault_store('0), .commit_illegal_inst('0),
          .commit_inst_type(typ), .commit_elim(8'b00000100), .rob_interrupt(irq),
          .reclaim(reclaim), .alloc_total());
        ren_rat #(.N(1), .NR(1)) u_rat (
          .clk, .rst_n, .rd_areg(unused_a), .rd_preg(), .alloc_fire('0),
          .alloc_areg(unused_a), .alloc_preg(unused_p), .reclaim, .commit_areg(rd_in),
          .commit_preg(tag_in), .flush(irq), .mispred('0), .ckpt_rat('0), .snapshot(), .spec_rat());
      end
    end
    if (1) begin : u_prf
      prf_regfile #(.LANES(1)) u_regfile (
        .clk, .rst_n, .reg_wr_en(en), .reg_wr_data(data), .rd_addr(unused_read), .rd_data());
    end
  end
  `include "huma_gpr.svh"

  task automatic tick;
    #1 clk = 1; #1 clk = 0; #1;
  endtask
  initial begin
    clk = 0; rst_n = 0; irq = 0; valid = 0; pf = 0; en = 0;
    for (int k = 0; k < 8; k++) begin
      typ[k] = ITYPE_ADD; rd_in[k] = 6'd7; tag_in[k] = 7'(40+k);
      data[40+k] = 32'hface0000 + k;
    end
    tick();
    assert (huma_gpr_consistent && huma_gpr_arch[7] == 0 && huma_gpr_we == 0);
    rst_n = 1;
    valid = '1; pf = 8'b00010000;
    rd_in[1] = 0; rd_in[2] = 3; tag_in[2] = 40;
    rd_in[3] = 32; typ[5] = ITYPE_ECALL;
    rd_in[6] = 8; tag_in[6] = 0;
    en[47:40] = '1; en[0] = 1; data[0] = '1;
    tick();
    assert (huma_gpr_consistent && huma_gpr_we == 8'b11000101);
    assert (huma_gpr_before[7] == 0 && huma_gpr_after[6][7] == 32'hface0000);
    assert (huma_gpr_after[7][7] == 32'hface0007 && huma_gpr_arch[3] == 32'hface0000);
    assert (huma_gpr_arch[0] == 0 && huma_gpr_arch[8] == 0);
    irq = 1; en = 0;
    tick();
    assert (huma_gpr_consistent && huma_gpr_we == 0 && huma_gpr_before[7] == 32'hface0007);
    // Deliberately violate the physical-register frame.  No commit writes x7.
    irq = 0; valid = 0; en[47] = 1; data[47] = 32'hbad;
    tick();
    assert (!huma_gpr_consistent && !huma_gpr_agree[7] && huma_gpr_arch[7] == 32'hbad);
    rst_n = 0;
    tick();
    assert (huma_gpr_consistent && huma_gpr_arch[7] == 0);
    $finish;
  end
endmodule
