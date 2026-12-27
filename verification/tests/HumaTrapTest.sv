// ROB payloads are test inputs. Privilege is set through CSR execute,
// commit and MRET, leaving the actual trap logic and CSR bank intact.
module HumaTrapTest;
  import rob_pkg::*;
  rob_entry_t entry;
  logic clk = 0, rst_n = 0, we = 0, retire = 0;
  logic [31:0] data;
  logic [11:0] idx = 12'h300;
  logic inject = 0, read_only = 0;
  wire request;
  wire irq = request && retire;
  wire exception, mret, sret, ecall, bp, pi, pl, ps, illegal, grant, trap;
  wire [1:0] privilege;
  rob_trap_ctrl rob (
    .single_commit(retire), .interrupt_fire(irq), .single_uop(entry), .ftq_resp_pc('0),
    .exception, .mret, .sret, .ecall, .breakpoint(bp), .page_fault_inst(pi),
    .page_fault_load(pl), .page_fault_store(ps), .illegal_inst(illegal),
    .rob2csr_commit(grant)
  );
  csr bank (
    .clk, .rst_n, .exe2csr_we(we), .exe2csr_re(read_only), .exe2csr_idx(idx),
    .exe2csr_wdata(data), .exe2csr_wcmd(2'd1),
    .rob_bcast_mret(mret), .rob_bcast_sret(sret), .rob_bcast_ecall(ecall),
    .rob_bcast_breakpoint(bp), .rob_bcast_page_fault_inst(pi),
    .rob_bcast_page_fault_load(pl), .rob_bcast_page_fault_store(ps),
    .rob_bcast_illegal_inst(illegal), .rob_bcast_trap_val('0), .rob_bcast_pc('0),
    .rob2csr_interrupt_resp(irq), .rob2csr_commit(grant), .rob2csr_fflags('0),
    .rob2csr_fs_dirty(1'b0), .interrupt_inject_external_irq_pending_valid(inject),
    .interrupt_inject_external_irq_pending(inject),
    .interrupt_inject_supervisor_external_irq_pending_valid(1'b0),
    .interrupt_inject_supervisor_external_irq_pending(1'b0),
    .interrupt_inject_timer_irq_pending_valid(1'b0),
    .interrupt_inject_timer_irq_pending(1'b0),
    .csr2rob_interrupt_req(request), .csr2front_trap_pc_vld(trap), .csr_status_privilege(privilege)
  );
  task automatic tick;
    #1; clk = 1; #1; clk = 0; #1;
  endtask

  task automatic csr_write(input logic [11:0] addr, input logic [31:0] value);
    retire = 0; idx = addr; data = value; we = 1; tick();
    we = 0; entry.itype = ITYPE_CSR; retire = 1; tick();
    retire = 0;
  endtask

  int tested = 0, conflicts = 0;
  initial begin
    for (int mode = 0; mode < 4; mode++) begin
      rst_n = 0; retire = 0; entry = '0; tick();
      rst_n = 1; we = 1; data = mode << 11; tick();
      we = 0; retire = 1; entry.itype = ITYPE_CSR; tick();
      entry.itype = ITYPE_MRET; tick();
      assert (privilege == mode[1:0]);
      // No more edges until the next reset. Check one snapshot per payload.
      for (int kind = 0; kind < 32; kind++) begin
        for (int flags = 0; flags < 16; flags++) begin
          logic conflict;
          entry.itype = kind[4:0];
          {entry.pf_inst, entry.pf_load, entry.pf_store, entry.illegal_inst} = flags[3:0];
          #1;
          conflict = (entry.itype == ITYPE_ECALL && mode == 2) ||
            ((entry.itype == ITYPE_MRET || entry.itype == ITYPE_SRET) && flags != 0);
          assert ((exception != trap) == conflict)
            else $fatal(1, "mode=%d kind=%d flags=%h rob=%b csr=%b", mode, kind, flags, exception, trap);
          assert (grant == (entry.itype == ITYPE_CSR && flags == 0));
          tested++;
          if (conflict) conflicts++;
        end
      end
    end
    assert (tested == 2048 && conflicts == 136);
    $display("ROB/CSR trap test passed, %0d payloads, %0d predicted disagreements", tested, conflicts);
    // Directed RV32 legacy test. The ROB and execute inputs are driven
    // here, the interrupt request comes from the actual CSR register file.
    rst_n = 0; retire = 0; entry = '0; tick(); rst_n = 1;
    csr_write(12'h304, 32'h800); // mie.MEIE
    csr_write(12'h300, 32'h8);   // mstatus.MIE
    idx = 12'h340; data = 32'h13579bdf; we = 1; inject = 1; tick();
    we = 0; inject = 0; retire = 1; #1;
    assert (request && trap && !grant && !illegal);
    tick();
    assert (bank.regs[csr_pkg::R_MSCRATCH] == 0);
    retire = 0; idx = 12'h342; read_only = 1; tick();
    read_only = 0; retire = 1; #1;
    assert (!irq && grant && bank.commit_fire && bank.pending_idx == 12'h340);
    tick();
    assert (bank.regs[csr_pkg::R_MSCRATCH] == 32'h13579bdf);
    $display("RV32 legacy reproduced pending MSCRATCH write after interrupt on next CSR grant without execute write");
    // The same interrupted-command path can change assertion 33 on an
    // unrelated CSR read. MSTATUS.MXR is visible in both models.
    rst_n = 0; retire = 0; entry = '0; tick(); rst_n = 1;
    csr_write(12'h304, 32'h800);
    csr_write(12'h300, 32'h8);
    idx = 12'h300; data = 32'h00080000; we = 1; inject = 1; tick();
    we = 0; inject = 0; retire = 1; #1;
    assert (request && trap && !grant && !illegal);
    tick();
    assert (bank.regs[csr_pkg::R_MSTATUS][19] == 0);
    retire = 0; idx = 12'h342; read_only = 1; tick();
    read_only = 0; retire = 1; #1;
    assert (!irq && grant && bank.commit_fire && bank.pending_idx == 12'h300);
    tick();
    assert (bank.regs[csr_pkg::R_MSTATUS] == 32'h00080000);
    $display("RV32 legacy reproduced pending MSTATUS.MXR write on subsequent MCAUSE read");
    $finish;
  end
endmodule
