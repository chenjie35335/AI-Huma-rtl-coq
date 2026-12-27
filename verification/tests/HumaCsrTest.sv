// Standalone RV32 bank with the same hierarchy as the core monitor.
// The exceptions and grants in this test are inputs to the CSR block.
// This checks CSR edge timing, not reachability through the ROB.
module HumaCsrTest;
  logic clk = 0, rst_n = 0, we = 0, commit = 0;
  logic [11:0] idx;
  logic [31:0] data;
  logic [1:0] cmd;
  logic irq = 0, ecall = 0, mret = 0, sret = 0, pf = 0;
  logic timer = 0, ext = 0, seip = 0;
  wire rob_bcast_exception = irq | ecall | pf;
  if (1) begin : u_back
    csr u_csr (
      .clk, .rst_n,
      .exe2csr_we(we), .exe2csr_re(1'b0), .exe2csr_idx(idx),
      .exe2csr_wdata(data), .exe2csr_wcmd(cmd),
      .rob_bcast_mret(mret), .rob_bcast_sret(sret), .rob_bcast_ecall(ecall),
      .rob_bcast_breakpoint(1'b0), .rob_bcast_page_fault_inst(1'b0),
      .rob_bcast_page_fault_load(pf), .rob_bcast_page_fault_store(1'b0),
      .rob_bcast_illegal_inst(1'b0), .rob_bcast_trap_val(32'hbeef0000),
      .rob_bcast_pc(32'h80001000), .rob2csr_interrupt_resp(irq),
      .rob2csr_commit(commit), .rob2csr_fflags('0), .rob2csr_fs_dirty(1'b0),
      .interrupt_inject_external_irq_pending_valid(1'b1),
      .interrupt_inject_external_irq_pending(ext),
      .interrupt_inject_supervisor_external_irq_pending_valid(1'b1),
      .interrupt_inject_supervisor_external_irq_pending(seip),
      .interrupt_inject_timer_irq_pending_valid(1'b1),
      .interrupt_inject_timer_irq_pending(timer)
    );
  end
  `include "huma_csr.svh"

  task automatic tick;
    logic [577:0] predicted;
    #1;
    predicted = {huma_csr_next_mode, huma_csr_next_mtvec, huma_csr_next_mepc,
      huma_csr_next_mcause, huma_csr_next_mie, huma_csr_next_mip,
      huma_csr_next_mtval, huma_csr_next_mscratch, huma_csr_next_mstatus,
      huma_csr_next_mideleg, huma_csr_next_medeleg, huma_csr_next_sepc,
      huma_csr_next_stvec, huma_csr_next_scause, huma_csr_next_sscratch,
      huma_csr_next_stval, huma_csr_next_satp, huma_csr_next_mhartid, huma_csr_next_misa};
    clk = 1;
    #1;
    if (rst_n) assert(predicted == {huma_csr_mode, huma_csr_mtvec, huma_csr_mepc,
      huma_csr_mcause, huma_csr_mie, huma_csr_mip, huma_csr_mtval,
      huma_csr_mscratch, huma_csr_mstatus, huma_csr_mideleg, huma_csr_medeleg,
      huma_csr_sepc, huma_csr_stvec, huma_csr_scause, huma_csr_sscratch,
      huma_csr_stval, huma_csr_satp, huma_csr_mhartid, huma_csr_misa});
    assert ((huma_csr_mip | {20'b0, huma_csr_irq_lines}) == u_back.u_csr.regs[csr_pkg::R_MIP]);
    clk = 0;
    #1;
  endtask

  task automatic write_csr(input logic [11:0] addr, input logic [31:0] d, input logic [1:0] c);
    idx = addr; data = d; cmd = c; we = 1; tick();
    we = 0; commit = 1; tick(); commit = 0;
  endtask

  initial begin
    tick(); rst_n = 1;
    assert (huma_csr_mode == 3 && huma_csr_misa == 32'h40141103);
    // Exercise each bit of both status write ports and overwrite through
    // the alias. Compare only the domain hidden by the MSTATUS read mask.
    for (int bitno = 0; bitno < 32; bitno++) begin
      logic [31:0] one;
      one = 32'b1 << bitno;
      write_csr(12'h300, one, 1);
      assert ((huma_csr_mstatus & 32'hff81e615) == (one & 32'h8001e011));
      write_csr(12'h100, ~one, 1);
      assert ((huma_csr_mstatus & 32'hff81e615) == (~one & 32'h8001e011));
      write_csr(12'h340, one, 1);
      assert ((huma_csr_mstatus & 32'hff81e615) == (~one & 32'h8001e011));
    end
    rst_n = 0; tick(); rst_n = 1;
    assert (huma_csr_mstatus == 0);
    write_csr('h340, 'ha5, 1);
    write_csr('h340, 'h52, 2);
    write_csr('h340, 'h30, 3);
    assert (huma_csr_mscratch == 'hc7);
    write_csr('h180, 'h80401234, 1);
    assert (huma_csr_satp == 32'h80401234);
    write_csr('h302, 'h2000, 1);
    write_csr('h300, 'h800, 1);
    mret = 1; tick(); mret = 0;
    assert (huma_csr_mode == 1);
    pf = 1; tick(); pf = 0;
    assert (huma_csr_mode == 1 && huma_csr_scause == 13 &&
      huma_csr_stval == 32'hbeef0000 && huma_csr_sepc == 32'h80001000);
    sret = 1; tick(); sret = 0;
    ecall = 1; tick(); ecall = 0;
    assert (huma_csr_mode == 3 && huma_csr_mcause == 9 && huma_csr_mepc == 32'h80001000);
    write_csr('h304, 'h880, 1);
    write_csr('h300, 'h8, 1);
    timer = 1; ext = 1; seip = 1;
    assert (huma_csr_irq_lines == 0);
    tick();
    assert (huma_csr_irq_lines == 12'h880 && huma_csr_mip == 'h200);
    irq = 1; #1;
    assert (huma_csr_exception && huma_csr_interrupt && huma_csr_trap);
    tick(); irq = 0;
    // Legacy timer beats external. CheckerWithAction selects MEI (11).
    assert (huma_csr_mcause == 32'h80000007);
    $display("RV32 CSR observation test passed");
    $finish;
  end
endmodule
