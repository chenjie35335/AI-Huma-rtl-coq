// xRET and cross-line PC reproducer. The only stimulus is a short ROM and its DDR responses.
module HumaReturnSoc import ttg_cfg_pkg::*; import csr_pkg::*; ();
  bit clk, rst_n;
  logic [31:0] insn0, insn1, insn2;
  logic [5:0] arid, rid;
  logic [31:0] addr, base;
  logic [7:0] arlen, remain;
  logic arvalid, rvalid, rready;
  logic [255:0] data;
  int cycle, div_count, gap;
  // The optional slot-1 prefix models a different allowed checker input.
  // Capture this selection before the first edge. Slot selection never drives the CPU.
  bit slot1_prefix, line_test;
  wire [2:0] sel = slot1_prefix && cycle < (line_test ? 60 : 40) ? 3'd1 : 3'd0;
  soc_top soc (
    .clk, .clk_cpu(clk), .rst_n, .huma_sel(sel),
    .d_arvalid(arvalid), .d_arready(!rvalid), .d_arid(arid), .d_araddr(addr), .d_arlen(arlen),
    .d_rvalid(rvalid), .d_rready(rready), .d_rdata(data), .d_rid(rid),
    .d_awready('1), .d_wready('1), .d_bvalid('0), .d_bid('0), .d_bresp('0),
    .env_modeled('0), .env_rdata('0),
    .interrupt_inject_external_irq_pending('0), .interrupt_inject_external_irq_pending_valid('0),
    .interrupt_inject_supervisor_external_irq_pending('0), .interrupt_inject_supervisor_external_irq_pending_valid('0),
    .interrupt_inject_timer_irq_pending('0), .interrupt_inject_timer_irq_pending_valid('0)
  );
  always #5 clk = !clk;
  initial begin
    if (!$value$plusargs("first=%h",insn0)) insn0 = 32'h14115073; // csrrwi x0, sepc, 2
    if (!$value$plusargs("second=%h",insn1)) insn1 = 32'h10200073;
    if (!$value$plusargs("third=%h",insn2)) insn2 = 32'h00000013;
    slot1_prefix = $test$plusargs("slot1_prefix");
    line_test = $test$plusargs("line_test");
    if (!$value$plusargs("div_count=%d",div_count)) div_count = 0;
    if (!$value$plusargs("gap=%d",gap)) gap = 0;
    repeat (5) @(negedge clk);
    rst_n = 1;
    repeat (500) @(negedge clk);
    $fatal(1,"timeout");
  end
  always_comb begin
    for(int w=0;w<8;w++)
      data[32*w+:32] = base+4*w == 0 ? insn0 : base+4*w == 4 ? insn1 : base+4*w == 8 ? insn2 :
        (div_count > 0 && base+4*w >= 32'h80000040 - 4*(gap+div_count) && base+4*w < 32'h80000040 - 4*gap)
        ? 32'h0200d0b3 : 32'h00000013; // divu x1,x1,x0
  end
  always @(posedge clk) begin
    cycle <= cycle + 1;
    if (!rst_n) rvalid <= 0;
    else if (arvalid && !rvalid) begin
      $display("cycle=%0d DDR address=%h len=%d",cycle,addr,arlen);
      base <= addr;
      remain <= arlen;
      rvalid <= 1;
      rid <= arid;
    end else if (rvalid && rready) begin
      base <= base + 32;
      remain <= remain - 1;
      rvalid <= remain != 0;
    end
    if (rst_n && line_test) for(int i=1;i<8;i++)
      if (soc.u_core.huma_valid[i] && soc.u_core.huma_pc[i] == 32'h80000040)
        $display("crossing slot=%0d prev=%h expected=%h actual=%h",i,soc.u_core.huma_pc[i-1],soc.u_core.huma_npc[i-1],soc.u_core.huma_pc[i]);
    if (rst_n && |soc.rob_commit_commit_entry_valid)
      $display("cycle=%0d ROB valid=%h kind=%0d flush=%b illegal=%b",
        cycle, soc.rob_commit_commit_entry_valid, soc.rob_commit_commit_entry_uop_type[0],
        soc.rob_bcast_flush, soc.u_core.u_back.u_csr.u_trap.illegal_inst);
  end

  `define CK soc.checker_i
  bit done;
  always @(negedge clk) begin
    if(done) $finish;
    if (line_test && cycle == (div_count > 0 ? 200 : 115)) $finish;
    if (`CK.io_instCommit_valid && !`CK.reset) begin
      $display("cycle=%0d pc=%h x=%h excp=%b irq=%b mode=%d->%d NPC=%h/%h MSTATUS=%h/%h MEPC=%h/%h SEPC=%h/%h misa=%h",
        cycle, `CK.io_instCommit_pc, `CK.io_instCommit_inst, `CK.io_instCommit_excp,
        `CK.io_interrupt, `CK.io_privilege_mode, `CK.io_nextPrivilege_mode,
        `CK.io_instCommit_npc, `CK.specCore_io_next_pc,
        `CK.io_nextPrivilege_csr_mstatus, `CK.specCore_io_next_privilege_csr_mstatus,
        `CK.io_nextPrivilege_csr_mepc, `CK.specCore_io_next_privilege_csr_mepc,
        `CK.io_nextPrivilege_csr_sepc, `CK.specCore_io_next_privilege_csr_sepc,
        `CK.io_nextPrivilege_csr_misa);
      if(`CK.io_instCommit_inst == 32'h30200073 || `CK.io_instCommit_inst == 32'h10200073) done=1;
    end
  end
endmodule
