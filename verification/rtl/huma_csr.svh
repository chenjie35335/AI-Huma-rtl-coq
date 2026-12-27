// Included inside the RV32 core_top. Sample only when rst_n and commit_valid.
// The trap signals are independently observable at the ROB and at the CSR bank.
// Both synchronous exceptions and accepted interrupts set InstCommit.excp.
wire huma_csr_exception = rob_bcast_exception;
wire huma_csr_interrupt = u_back.u_csr.rob2csr_interrupt_resp;
wire huma_csr_trap = u_back.u_csr.u_trap.trap_taken;
wire [1:0] huma_csr_mode = u_back.u_csr.u_trap.privilege_q;
wire [1:0] huma_csr_next_mode = u_back.u_csr.u_trap.privilege_d;

// The RV32 bank has one SEIP bit shared by software and injection. Preserve
// the stored S bits (including SEIP) in mip and present the stored M bits on
// irqLines. This reconstructs the pending bitmap at the arbitration input.
// New injections are sampled on the *next* edge, never on current irqLines.
wire [11:0] huma_csr_irq_lines = u_back.u_csr.regs[csr_pkg::R_MIP][11:0] & 12'h888;

// regs_d defaults to regs_q when regs_we is clear. Observe it directly to
// include arbitration between trap, commit and external injection. A change
// from an external SEIP overwrite is visible to the post-state comparison.
wire [31:0] huma_csr_mtvec = u_back.u_csr.regs[csr_pkg::R_MTVEC];
wire [31:0] huma_csr_next_mtvec = u_back.u_csr.u_regfile.regs_d[csr_pkg::R_MTVEC];
wire [31:0] huma_csr_mepc = u_back.u_csr.regs[csr_pkg::R_MEPC];
wire [31:0] huma_csr_next_mepc = u_back.u_csr.u_regfile.regs_d[csr_pkg::R_MEPC];
wire [31:0] huma_csr_mcause = u_back.u_csr.regs[csr_pkg::R_MCAUSE];
wire [31:0] huma_csr_next_mcause = u_back.u_csr.u_regfile.regs_d[csr_pkg::R_MCAUSE];
wire [31:0] huma_csr_mie = u_back.u_csr.regs[csr_pkg::R_MIE];
wire [31:0] huma_csr_next_mie = u_back.u_csr.u_regfile.regs_d[csr_pkg::R_MIE];
wire [31:0] huma_csr_mip = u_back.u_csr.regs[csr_pkg::R_MIP] & 32'h0000_0222;
wire [31:0] huma_csr_next_mip = u_back.u_csr.u_regfile.regs_d[csr_pkg::R_MIP] & 32'h0000_0222;
wire [31:0] huma_csr_mtval = u_back.u_csr.regs[csr_pkg::R_MTVAL];
wire [31:0] huma_csr_next_mtval = u_back.u_csr.u_regfile.regs_d[csr_pkg::R_MTVAL];
wire [31:0] huma_csr_mscratch = u_back.u_csr.regs[csr_pkg::R_MSCRATCH];
wire [31:0] huma_csr_next_mscratch = u_back.u_csr.u_regfile.regs_d[csr_pkg::R_MSCRATCH];
wire [31:0] huma_csr_mstatus = u_back.u_csr.regs[csr_pkg::R_MSTATUS];
wire [31:0] huma_csr_next_mstatus = u_back.u_csr.u_regfile.regs_d[csr_pkg::R_MSTATUS];
wire [31:0] huma_csr_mideleg = u_back.u_csr.regs[csr_pkg::R_MIDELEG];
wire [31:0] huma_csr_next_mideleg = u_back.u_csr.u_regfile.regs_d[csr_pkg::R_MIDELEG];
wire [31:0] huma_csr_medeleg = u_back.u_csr.regs[csr_pkg::R_MEDELEG];
wire [31:0] huma_csr_next_medeleg = u_back.u_csr.u_regfile.regs_d[csr_pkg::R_MEDELEG];
wire [31:0] huma_csr_sepc = u_back.u_csr.regs[csr_pkg::R_SEPC];
wire [31:0] huma_csr_next_sepc = u_back.u_csr.u_regfile.regs_d[csr_pkg::R_SEPC];
wire [31:0] huma_csr_stvec = u_back.u_csr.regs[csr_pkg::R_STVEC];
wire [31:0] huma_csr_next_stvec = u_back.u_csr.u_regfile.regs_d[csr_pkg::R_STVEC];
wire [31:0] huma_csr_scause = u_back.u_csr.regs[csr_pkg::R_SCAUSE];
wire [31:0] huma_csr_next_scause = u_back.u_csr.u_regfile.regs_d[csr_pkg::R_SCAUSE];
wire [31:0] huma_csr_sscratch = u_back.u_csr.regs[csr_pkg::R_SSCRATCH];
wire [31:0] huma_csr_next_sscratch = u_back.u_csr.u_regfile.regs_d[csr_pkg::R_SSCRATCH];
wire [31:0] huma_csr_stval = u_back.u_csr.regs[csr_pkg::R_STVAL];
wire [31:0] huma_csr_next_stval = u_back.u_csr.u_regfile.regs_d[csr_pkg::R_STVAL];
wire [31:0] huma_csr_satp = u_back.u_csr.regs[csr_pkg::R_SATP];
wire [31:0] huma_csr_next_satp = u_back.u_csr.u_regfile.regs_d[csr_pkg::R_SATP];
wire [31:0] huma_csr_mhartid = u_back.u_csr.regs[csr_pkg::R_MHARTID];
wire [31:0] huma_csr_next_mhartid = u_back.u_csr.u_regfile.regs_d[csr_pkg::R_MHARTID];
wire [31:0] huma_csr_misa = u_back.u_csr.regs[csr_pkg::R_MISA];
wire [31:0] huma_csr_next_misa = u_back.u_csr.u_regfile.regs_d[csr_pkg::R_MISA];
