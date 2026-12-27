// Actual divider, control and result tags. Check against the Sv32 RiscvTrans
// in M mode. Unconnected reference inputs use Verilator's zero init.
module huma_div_tb import ttg_cfg_pkg::*; ();
  bit clk, rst_n, en, consume, flush;
  logic [1:0] func3;
  logic [31:0] lhs, rhs, result, wb, next_x3;
  logic [4:0] rd;
  logic complete, ready, done_we, exc;
  logic [ROB_IDX_WIDTH-1:0] idx;
  logic [PRF_IDX_WIDTH-1:0] dst;
  wire [31:0] inst = {7'd1,5'd2,5'd1,1'b1,func3,5'd3,7'h33};
  RiscvTrans ref_core(.io_valid(1'b1), .io_now_pc(32'h80000000),
    .io_now_privilege_mode(2'd3), .io_fetch_0_data(inst[15:0]),
    .io_fetch_1_data(inst[31:16]), .io_now_reg_1(lhs), .io_now_reg_2(rhs),
    .io_commit_rdAddr(rd), .io_commit_rdData(wb), .io_next_reg_3(next_x3),
    .io_commit_exception(exc));
  div_unit dut(.clk, .rst_n, .en, .consume, .flush, .flush_mask('1),
    .clear_mask('0), .func3, .is_word(1'b0), .src1_rdata(lhs), .src2_rdata(rhs),
    .rob_idx(7'd42), .dest_preg(7'd35), .dest_en(1'b1), .br_mask('0),
    .complete, .ready, .result, .done_rob_idx(idx), .done_dest_preg(dst),
    .done_dest_en(done_we));

  task automatic tick;
    #1; clk=1; #1; clk=0; #1;
  endtask
  task automatic check(input logic [1:0] op, input logic [31:0] x,y);
    logic [31:0] want;
    assert(ready);
    func3=op; lhs=x; rhs=y; en=1; #1;
    assert(!exc && rd == 3 && next_x3 == wb);
    want=wb;
    tick(); en=0; lhs=~x; rhs=~y; func3=~op;
    repeat (15) begin
      assert(!complete && !ready); tick();
    end
    repeat (3) begin
      assert(complete && !ready && idx==42 && dst==35 && done_we);
      assert(result == want) else $fatal(1, "op=%x x=%x y=%x got=%x ref=%x",op,x,y,result,want);
      tick();
    end
    consume=1; tick(); consume=0; #1;
  endtask
  logic [31:0] edge_case [8] = '{0,1,2,3,32'h7fffffff,32'h80000000,32'h80000001,32'hffffffff};
  initial begin
    tick(); rst_n=1;
    en=1; tick(); en=0; repeat(5) tick(); flush=1; tick(); flush=0;
    assert(ready && !complete);
    for (int i=0; i<4; i++) begin
      foreach(edge_case[a]) foreach(edge_case[b]) check(i[1:0],edge_case[a],edge_case[b]);
      repeat(1024) check(i[1:0],$urandom,$urandom);
    end
    $display("PASS: DIV/DIVU/REM/REMU, 4352 checks plus cancellation");
    $finish;
  end
endmodule
