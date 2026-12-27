// Direct the ROB head and CSR execution inputs. The DUT drives interrupt
// arbitration, trap priority, CSR read/write enables and the write buffer.
// This local trace does not exercise fetch, rename or scheduling.
module HumaCsrResidual;
  import rob_pkg::*;
  logic clk = 0, rst_n = 0, csr_en = 0, ext = 0, head = 0, complete = 0;
  logic irq, commit, drop, req, one, flush, we, re;
  logic [11:0] idx, idxin;
  logic [31:0] data, operand, dout, pc, trap_val;
  logic [2:0] kind;
  logic [1:0] cmd;
  rob_entry_t uop;
  always_comb begin
    uop = '0;
    uop.itype = ITYPE_CSR;
  end
  rob_commit_ctrl arb(
    .empty(!head), .mispred(1'b0), .front_stall(1'b0),
    .interrupt_req(req), .committed_store_pending(1'b0), .head_valid({7'b0,head}),
    .head_complete({7'b0,complete}), .head_flush({7'b0,head}), .head_fence('0),
    .head_wfi('0), .single_commit(one), .interrupt_fire(irq)
  );
  rob_trap_ctrl trap(
    .single_commit(one), .interrupt_fire(irq), .single_uop(uop), .flush,
    .ftq_resp_pc(32'h80001000), .illegal_inst(drop), .rob2csr_commit(commit), .trap_val, .pc
  );
  exu_ctrl_csr_req execute_req(
    .csr_en, .func3(kind), .imm(kind == 1 ? 32'd1 : operand), .dest_preg(7'd3),
    .src2_is_imm(kind[2]), .src1_rdata(operand), .csr_idx(idxin), .we, .re, .idx,
    .wdata(data), .wcmd(cmd)
  );
  csr dut(
    .clk, .rst_n,
    .exe2csr_we(we), .exe2csr_re(re), .exe2csr_idx(idx),
    .exe2csr_wdata(data), .exe2csr_wcmd(cmd),
    .rob_bcast_mret(1'b0), .rob_bcast_sret(1'b0), .rob_bcast_ecall(1'b0),
    .rob_bcast_breakpoint(1'b0), .rob_bcast_page_fault_inst(1'b0),
    .rob_bcast_page_fault_load(1'b0), .rob_bcast_page_fault_store(1'b0),
    .rob_bcast_illegal_inst(drop), .rob_bcast_trap_val(trap_val),
    .rob_bcast_pc(pc), .rob2csr_interrupt_resp(irq),
    .rob2csr_commit(commit), .rob2csr_fflags('0), .rob2csr_fs_dirty(1'b0),
    .interrupt_inject_external_irq_pending_valid(1'b1),
    .interrupt_inject_external_irq_pending(ext),
    .interrupt_inject_supervisor_external_irq_pending_valid(1'b0),
    .interrupt_inject_supervisor_external_irq_pending(1'b0),
    .interrupt_inject_timer_irq_pending_valid(1'b1),
    .interrupt_inject_timer_irq_pending(1'b0), .csr2rob_interrupt_req(req), .csr2exe_rdata(dout)
  );
  task automatic tick;
    #1; clk = 1; #1; clk = 0; #1;
  endtask
  task automatic retire;
    head = 0; complete = 0;
    repeat (4) tick();
  endtask
  task automatic write_csr(input logic [11:0] a, input logic [31:0] v);
    head = 1; csr_en = 1; idxin = a; operand = v; kind = 1; tick();
    csr_en = 0; tick(); complete = 1; #1;
    assert(commit && dut.commit_fire && !irq);
    tick(); retire();
  endtask
  task automatic read_mip(input logic residual);
    head = 1; csr_en = 1; idxin = 12'h344; operand = 0; kind = 2;
    #1;
    $display("CSRRS mip,x0  re=%b we=%b dout=%h", re, we, dout);
    assert(re && !we && dout == 0);
    tick(); csr_en = 0; tick(); complete = 1;
    #1;
    $display("Read-only retirement  commit=%b fire=%b idx=%h", commit, dut.commit_fire, dut.pending_idx);
    assert(commit && !irq && dut.commit_fire == residual);
    if (residual) assert(dut.pending_idx == 12'h344 && dut.commit_wdata == 2);
    tick();
    $display("MIP after read-only instruction = %h", dut.regs[csr_pkg::R_MIP]);
    // Reproduce the known discrepancy. A fixed implementation will no longer set SSIP here.
    assert(dut.regs[csr_pkg::R_MIP] == (residual ? 32'h2 : 32'h0));
    retire();
  endtask
  initial begin
    tick(); rst_n = 1;
    write_csr(12'h304, 32'h800); // mie.MEIE
    write_csr(12'h300, 32'h8);   // mstatus.MIE
    read_mip(0);
    head = 1; csr_en = 1; idxin = 12'h344; operand = 2; kind = 5; ext = 1;
    #1; assert(we && !req && !one); tick();
    csr_en = 0; ext = 0;
    #1;
    $display("Interrupted CSRRWI mip,2  irq=%b single=%b commit=%b drop=%b pending=%b",
             irq, one, commit, drop, dut.u_wbuf.we_q);
    assert(irq && one && flush && !commit && !drop && dut.u_wbuf.we_q);
    tick(); head = 0;
    repeat (20) begin
      tick();
      assert(!irq && !commit && dut.u_wbuf.we_q);
    end
    read_mip(1);
    $finish;
  end
endmodule
