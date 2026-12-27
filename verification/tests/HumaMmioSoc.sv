// Only external SoC pins are driven. One read via the modeled-device port.
module HumaMmioSoc import ttg_cfg_pkg::*; import csr_pkg::*; ();
  bit clk, rst_n, done;
  logic [5:0] arid, rid;
  logic [31:0] addr, base, load, env_rdata, env_rd_addr;
  logic [7:0] arlen, remain;
  logic arvalid, rvalid, rready, env_rd_en;
  logic [2:0] env_rd_func3;
  logic [255:0] data;
  int cycle;
  soc_top soc (
    .clk, .clk_cpu(clk), .rst_n, .huma_sel(3'd0),
    .d_arvalid(arvalid), .d_arready(!rvalid), .d_arid(arid), .d_araddr(addr), .d_arlen(arlen),
    .d_rvalid(rvalid), .d_rready(rready), .d_rdata(data), .d_rid(rid),
    .d_awready('1), .d_wready('1), .d_bvalid('0), .d_bid('0), .d_bresp('0),
    .env_modeled(1'b1), .env_rdata, .env_rd_en, .env_rd_addr, .env_rd_func3,
    .interrupt_inject_external_irq_pending('0), .interrupt_inject_external_irq_pending_valid('0),
    .interrupt_inject_supervisor_external_irq_pending('0), .interrupt_inject_supervisor_external_irq_pending_valid('0),
    .interrupt_inject_timer_irq_pending('0), .interrupt_inject_timer_irq_pending_valid('0)
  );
  always #5 clk = !clk;

  initial begin
    if (!$value$plusargs("load=%h", load)) load = 32'h00008103; // lb x2,0(x1)
    if (!$value$plusargs("value=%h", env_rdata)) env_rdata = 32'h80;
    repeat (5) @(negedge clk);
    rst_n = 1;
    repeat (300) @(negedge clk);
    $fatal(1,"MMIO load did not retire");
  end
  always_comb begin
    for (int w=0;w<8;w++)
      data[32*w+:32] = base+4*w == 0 ? 32'h100000b7 : // lui x1,0x10000
                       base+4*w == 4 ? load : 32'h00000013;
  end

  always @(posedge clk) begin
    cycle <= cycle + 1;
    if (!rst_n) rvalid <= 0;
    else if (arvalid && !rvalid) begin
      base <= addr;
      remain <= arlen;
      rvalid <= 1;
      rid <= arid;
    end else if (rvalid && rready) begin
      base <= base + 32;
      remain <= remain - 1;
      rvalid <= remain != 0;
    end
    if (rst_n && env_rd_en)
      $display("request cycle=%0d addr=%h f3=%0d data=%h",cycle,env_rd_addr,env_rd_func3,env_rdata);
  end

  `define CK soc.checker_i
  always @(negedge clk) begin
    if (done) $finish;
    if (`CK.io_instCommit_valid && !`CK.reset) begin
      $display("commit cycle=%0d pc=%h insn=%h excp=%b irq=%b mem=%b addr=%h width=%0d raw=%h wen=%b rd=%0d dut=%h ref=%h",
        cycle,`CK.io_instCommit_pc,`CK.io_instCommit_inst,`CK.io_instCommit_excp,`CK.io_interrupt,
        `CK.io_mem_read_valid,`CK.io_mem_read_addr,`CK.io_mem_read_memWidth,`CK.io_mem_read_data,
        `CK.io_writeback_rdWen,`CK.io_writeback_rdAddr,`CK.io_writeback_rdData,`CK.specCore_io_commit_rdData);
      if (`CK.io_instCommit_inst == load) done = 1;
    end
  end
endmodule
