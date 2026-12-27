From Coq Require Import List ZArith Bool PeanoNat.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
Local Open Scope Z_scope.
From HumaGprSelect Require Export CircuitNotation.

Definition generated_module : @VModuleDecl SignalIds.vid := #[
module ttg_first_set (
  input logic [7:0] req,
  output logic [7:0] onehot,
  output logic any);
  always_comb
    begin
      onehot = (req & $unsigned((8'(((~req) + 8'd1)) & 8'h0xff)));
      any = (|req);
    end
endmodule
].

Import ListNotations.
Definition generated_inputs : list SignalIds.vid := fst (getIOIds generated_module).
Definition generated_outputs : list SignalIds.vid := snd (getIOIds generated_module).
Definition generated_registers : list SignalIds.vid := [].
