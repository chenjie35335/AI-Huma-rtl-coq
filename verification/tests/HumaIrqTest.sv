// Exhaustive enabled IRQ patterns at an interruptible ROB edge.
// The CSR inputs are raw test vectors, not a reachability claim.
module HumaIrqTest;
  import csr_pkg::*;
  logic clk = 0, prepare = 0;
  logic [31:0] regs [NREG];
  wire [31:0] writes [NREG];
  wire enables [NREG];
  wire [1:0] actual_mode;
  wire [31:0] ref_status, ref_mepc, ref_sepc, ref_mcause, ref_scause, ref_mtval, ref_stval;
  function automatic logic [31:0] post(input int k);
    return enables[k] ? writes[k] : regs[k];
  endfunction
  logic [31:0] status, mip, deleg, mtvec, stvec;
  logic [1:0] mode;
  wire [2:0] m, s;
  wire irq, trap_m, trap_s, mi, si;
  wire [3:0] mc, sc;
  wire [31:0] mpc, spc, cause, ref_pc;
  wire [1:0] ref_mode;
  csr_irq requests(.mstatus(status), .mie(32'haaa), .mip, .mideleg(deleg),
    .privilege(mode), .m_pending(m), .s_pending(s), .interrupt_req(irq));
  csr_trap_class choose(.privilege(mode), .medeleg('0), .m_pending(m), .s_pending(s),
    .interrupt_resp(irq), .ecall(1'b0), .page_fault_inst(1'b0), .page_fault_load(1'b0),
    .page_fault_store(1'b0), .illegal_inst(1'b0), .breakpoint(1'b0),
    .m_trap(trap_m), .s_trap(trap_s), .m_is_irq(mi), .s_is_irq(si), .m_code(mc), .s_code(sc));
  csr_trap_target mtarget(.tvec(mtvec), .is_interrupt(mi), .cause_code(mc), .target_pc(mpc));
  csr_trap_target starget(.tvec(stvec), .is_interrupt(si), .cause_code(sc), .target_pc(spc));
  // Load each mode via a real MRET edge before sampling combinational trap writes.
  always_comb begin
    for (int r=0; r<NREG; r++) regs[r] = 32'h12340000 + r;
    regs[R_MSTATUS] = status;
    if (prepare) regs[R_MSTATUS][12:11] = mode;
    regs[R_MEDELEG] = 0;
    regs[R_MTVEC] = mtvec;
    regs[R_STVEC] = stvec;
  end
  csr_trap trap(.clk, .rst_n(1'b1), .regs, .m_pending(m), .s_pending(s),
    .interrupt_resp(irq && !prepare), .mret(prepare), .sret(1'b0), .ecall(1'b0),
    .page_fault_inst(1'b0), .page_fault_load(1'b0), .page_fault_store(1'b0),
    .illegal_inst(1'b0), .breakpoint(1'b0), .trap_val('1), .pc(32'h80000000),
    .privilege(actual_mode), .wr_en(enables), .wr_val(writes));
  RiscvTrans model(.io_valid(1'b1), .io_irqLines(mip[11:0] & 12'h888),
    .io_now_privilege_mode(mode), .io_now_privilege_csr_mstatus(status),
    .io_now_privilege_csr_mie(32'haaa), .io_now_privilege_csr_mip(mip & 32'h222),
    .io_now_privilege_csr_mideleg(deleg), .io_now_privilege_csr_mtvec(mtvec),
    .io_now_privilege_csr_stvec(stvec), .io_now_privilege_csr_satp('0),
    .io_fetch_0_data(16'h0013), .io_fetch_1_data('0), .io_fetch_0_fault(1'b0),
    .io_fetch_1_fault(1'b0), .io_now_pc(32'h80000000), .io_event_intrNO(cause),
    .io_now_privilege_csr_mepc(regs[R_MEPC]), .io_now_privilege_csr_sepc(regs[R_SEPC]),
    .io_now_privilege_csr_mcause(regs[R_MCAUSE]), .io_now_privilege_csr_scause(regs[R_SCAUSE]),
    .io_now_privilege_csr_mtval(regs[R_MTVAL]), .io_now_privilege_csr_stval(regs[R_STVAL]),
    .io_next_privilege_csr_mepc(ref_mepc), .io_next_privilege_csr_sepc(ref_sepc),
    .io_next_privilege_csr_mcause(ref_mcause), .io_next_privilege_csr_scause(ref_scause),
    .io_next_privilege_csr_mtval(ref_mtval), .io_next_privilege_csr_stval(ref_stval),
    .io_next_privilege_csr_mstatus(ref_status),
    .io_next_privilege_mode(ref_mode), .io_next_pc(ref_pc));
  int count=0, taken=0, missed=0, wrong_mode=0, wrong_code=0;
  initial begin
    for (int i=0; i<16384; i++) begin
      logic undelegated, same_mode, domain_ok, mode_ok, code_ok;
      mode = i[1:0];
      status = 32'h9e3779b9 * i;
      {status[3],status[1]} = i[3:2];
      mip = '0;
      {mip[11],mip[7],mip[3],mip[9],mip[5],mip[1]} = i[9:4];
      deleg = '0;
      {deleg[9],deleg[5],deleg[1]} = i[12:10];
      mtvec = {31'h40000000,i[13]};
      stvec = {31'h48000000,i[13]};
      prepare = 1;
      #1 clk = 1;
      #1 clk = 0;
      prepare = 0;
      #1;
      assert (actual_mode == mode);
      undelegated = (mode != 3 || status[3]) && |(mip & ~deleg & 32'h222);
      assert ((cause != 0) == (irq || undelegated));
      if (!irq && cause != 0) missed++;
      if (irq) begin
        taken++;
        assert (trap_m || trap_s);
        same_mode = (|m) || !undelegated;
        domain_ok = (|m) ? !(m[2] && (m[0] || m[1])) :
          !undelegated && (s[2] || !(s[0] && s[1]));
        mode_ok = ref_mode == (trap_m ? 3 : 1);
        code_ok = cause == {28'b0,(trap_m ? mc : sc)};
        assert (mode_ok == same_mode);
        assert ((mode_ok && code_ok) == domain_ok);
        assert ((ref_pc == (trap_m ? mpc : spc)) == (i[13] ? domain_ok : same_mode));
        if (same_mode) begin
          assert (post(R_MSTATUS) == ref_status);
          assert (post(R_MEPC) == ref_mepc && post(R_SEPC) == ref_sepc);
          assert (post(R_MTVAL) == ref_mtval && post(R_STVAL) == ref_stval);
        end
        if (domain_ok) assert (post(R_MCAUSE) == ref_mcause && post(R_SCAUSE) == ref_scause);
        if (!mode_ok) wrong_mode++;
        if (mode_ok && !code_ok) wrong_code++;
      end
      count++;
    end
    assert (count==16384 && missed>0 && wrong_mode>0 && wrong_code>0);
    $display("IRQ sweep PASS samples=%0d taken=%0d reference_only=%0d mode_diff=%0d code_diff_same_mode=%0d",
      count, taken, missed, wrong_mode, wrong_code);
    $finish;
  end
endmodule
