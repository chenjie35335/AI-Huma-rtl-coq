// Exercise the monitor with real ITLB lookup/refill, I-cache lane slicing
// and FIFO storage pointers. Drive the control and FTQ ports explicitly.
module huma_fetch_tb import ttg_cfg_pkg::*; import icache_pkg::*; ();
  localparam int INST_FIFO_DEPTH = INSTRUCTION_FIFO_SIZE;
  localparam int F2B_FIFO_DEPTH = FRONT2BACK_FIFO_SIZE;
  logic clk, rst_n, req, response, fault, idle, read, pop, push, bypass, take, alloc;
  logic [31:0] pc;
  logic [129:0] huma_iwalk_response;
  logic [COMMIT_WIDTH-1:0] huma_valid, rob_commit_commit_entry_uop_page_fault_inst;
  logic [31:0] huma_pc [COMMIT_WIDTH];
  logic huma_csr_interrupt;
  logic [5:0] slot;
  logic [IC_LINE_W-1:0] line;

  if (1) begin : u_front
    if (1) begin : u_front
      wire f2b_use_bypass = bypass;
      logic [31:0] ic_fetch_pc, ic_fetch_group [FETCH_WIDTH];
      logic [FETCH_WIDTH-1:0] ic_inst_valid;
      if (1) begin : u_icache
        logic ppn_valid, page_fault;
        logic [19:0] ppn;
        wire resp_page_fault = idle && page_fault;
        icache_itlb #(.ENTRIES(ITLB_ENTRIES)) u_itlb (
          .clk, .rst_n, .itlb_flush('0), .refetch('0),
          .mmu_req_valid(req), .mmu_req_vtag(pc[31:12]),
          .csr_satp(32'h8000_0001), .csr_privilege(2'd1),
          .csr_mxr('0), .csr_sum('0), .csr_mprv('0), .csr_mpp('0),
          .ptw_req_ready('1), .ptw_resp_valid(response), .ptw_resp_fault(fault),
          .ptw_resp_vpn(pc[31:12]), .ptw_resp_leaf_level('0),
          .ptw_resp_leaf_ppn(20'h87654), .ptw_resp_leaf_perm(8'h49),
          .ppn_valid, .page_fault, .ppn, .ptw_req_valid(), .ptw_req_vpn(),
          .ptw_req_root_ppn(), .ptw_resp_consumed(), .ptw_flush());
        if (1) begin : u_ctl
          wire is_idle = idle;
          wire kill1 = 0;
          ic_regs_t r_q;
          always_comb begin
            r_q = IC_REGS_RESET;
            r_q.req_valid = req;
            r_q.ppn = 20'h87654;
          end
        end
        icache_resp u_resp (
          .resp_valid(read), .resp_pc(pc), .resp_page_fault, .resp_single_word('0),
          .resp_line(line), .fetch_pc(ic_fetch_pc), .fetch_group(ic_fetch_group),
          .inst_valid(ic_inst_valid), .page_fault_inst(), .upper_ok());
      end
      if (1) begin : u_fetch_buf
        if (1) begin : u_inst_fifo
          front_fifo #(.DEPTH(INST_FIFO_DEPTH)) u_fifo (
            .clk,.rst_n,.clear('0),.rd_en(pop),.wr_en(read),.drop_tail('0),
            .wdata(pc),.rd_valid(),.rdata(),.full(),.empty(),.size());
        end
      end
      if (1) begin : u_pred_path
        if (1) begin : u_f2b_fifo
          front_fifo #(.DEPTH(F2B_FIFO_DEPTH)) u_fifo (
            .clk,.rst_n,.clear('0),.rd_en(take),.wr_en(push),.drop_tail('0),
            .wdata('0),.rd_valid(),.rdata(),.full(),.empty(),.size());
        end
      end
    end
    if (1) begin : u_f2b
      wire can_read = take;
    end
  end
  if (1) begin : u_back
    if (1) begin : u_pre
      if (1) begin : u_pc
        wire wr_en = alloc;
        wire [5:0] wr_idx = slot;
      end
    end
    logic [FTQ_IDX_WIDTH-1:0] rob_commit_commit_entry_uop_ftq_idx [COMMIT_WIDTH];
    logic [FTQ_OFFSET_WIDTH-1:0] rob_commit_commit_entry_uop_ftq_offset [COMMIT_WIDTH];
    for (genvar i=0; i<COMMIT_WIDTH; i++) begin
      assign rob_commit_commit_entry_uop_ftq_idx[i] = slot;
      assign rob_commit_commit_entry_uop_ftq_offset[i] = 3'(i);
    end
  end
  `include "huma_fetch.svh"
  task automatic tick;
    #1 clk = 1; #1 clk = 0; #1;
  endtask
  initial begin
    clk=0; rst_n=0; req=0; response=0; fault=0; idle=1; read=0;
    pop=0; push=0; bypass=0; take=0; alloc=0; slot=63;
    huma_valid=0; huma_csr_interrupt=0; rob_commit_commit_entry_uop_page_fault_inst=0;
    pc=32'h4010_0ff8;
    for (int i=0; i<IC_WORDS; i++) line[32*i+:32] = 32'habc0_0000 + i;
    tick();
    // TLB miss. Accept a two-level path, then exchange the line.
    rst_n=1; req=1; tick();
    response=1;
    huma_iwalk_response = {1'b1,32'h1400,32'h801,1'b1,32'h2400,32'h21d95049};
    tick();
    req=0; response=0; idle=0; huma_iwalk_response='0; tick();
    read=1; tick();
    read=0; pop=1; take=1; bypass=1; alloc=1; tick();
    pop=0; take=0; bypass=0; alloc=0; idle=1;
    huma_pc[0]=pc; huma_pc[1]=pc+4; huma_valid=3;
    #1;
    assert (huma_fetch_valid==3 && huma_fetch_pa[0]==32'h87654ff8);
    assert (huma_fetch_pa[1]==32'h87654ffc && huma_fetch_word[1]==32'habc0000f);
    assert (huma_ipte_valid[0][1] && huma_ipte_data[0][1]==32'h801);
    assert (huma_ipte_valid[1][0] && huma_ipte_addr[1][0]==32'h2400);
    tick();
    // ITLB hit. An F2B write queues the group, then the back end stalls.
    huma_valid=0; slot=0; pc=32'h4010_0020; req=1; read=1; tick();
    req=0; read=0; pop=1; push=1; tick();
    pop=0; push=0; take=1; tick();
    take=0; tick();
    alloc=1; tick();
    alloc=0; huma_valid=1; huma_pc[0]=pc;
    #1;
    assert (huma_fetch_valid==1 && huma_fetch_pa[0]==32'h87654020);
    assert (huma_ipte_valid[0][0] && huma_ipte_data[0][0]==32'h21d95049);
    tick();
    huma_csr_interrupt=1; #1;
    assert (huma_fetch_valid==0 && !huma_ipte_valid[0][1]);
    tick();
    // Invalid root PTE. Keep its observation even without an ITLB fill.
    huma_csr_interrupt=0; huma_valid=0; slot=1; pc=32'h4050_0000; req=1; tick();
    huma_iwalk_response={1'b1,32'h1404,32'd0,65'd0};
    response=1; fault=1; read=1; tick();
    response=0; fault=0; read=0; req=0; pop=1; take=1; bypass=1; alloc=1; tick();
    alloc=0; pop=0; take=0; bypass=0;
    huma_pc[0]=pc; huma_valid=1; rob_commit_commit_entry_uop_page_fault_inst=1;
    #1;
    assert (huma_fetch_valid==0 && huma_ipte_valid[0][1] && !huma_ipte_valid[0][0]);
    assert (huma_ipte_addr[0][1]==32'h1404 && huma_ipte_data[0][1]==0);
    tick();
    $display("fetch monitor: miss/refill, hit, bypass, hold, IRQ and fault passed");
    $finish;
  end
endmodule
