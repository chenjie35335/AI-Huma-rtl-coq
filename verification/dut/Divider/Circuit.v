From Coq Require Import List ZArith Bool PeanoNat.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
Local Open Scope Z_scope.
From HumaDut.Divider Require Export CircuitNotation.

Definition generated_module : @VModuleDecl SignalIds.vid := #[
module div_step (
  input logic [31:0] rem_in,
  input logic [31:0] qd_in,
  input logic [31:0] divisor,
  output logic [31:0] rem_out,
  output logic [31:0] qd_out);
  logic [32:0] shifted;
  logic fits;
  always_comb
    begin
      shifted = $unsigned((33'((((33'd0) | ($unsigned((33'(rem_in) & 33'h0x1ffffffff)) << 32'd1)) | ($unsigned((33'(qd_in[31]) & 33'h0x1ffffffff)) << 32'd0))) & 33'h0x1ffffffff));
      fits = (shifted >= $unsigned((33'((((33'd0) | ((33'b0) << 32'd32)) | ($unsigned((33'(divisor) & 33'h0x1ffffffff)) << 32'd0))) & 33'h0x1ffffffff)));
      rem_out = (fits ? $unsigned((32'($unsigned((33'((shifted - $unsigned((33'((((33'd0) | ((33'b0) << 32'd32)) | ($unsigned((33'(divisor) & 33'h0x1ffffffff)) << 32'd0))) & 33'h0x1ffffffff)))) & 33'h0x1ffffffff))) & 32'h0xffffffff)) : shifted[31:0]);
      qd_out = $unsigned((32'((((32'd0) | ($unsigned((32'(qd_in[30:0]) & 32'h0xffffffff)) << 32'd1)) | ($unsigned((32'(fits) & 32'h0xffffffff)) << 32'd0))) & 32'h0xffffffff));
    end
endmodule
].

Import ListNotations.
Definition generated_inputs : list SignalIds.vid := fst (getIOIds generated_module).
Definition generated_outputs : list SignalIds.vid := snd (getIOIds generated_module).
Definition generated_registers : list SignalIds.vid := [].
