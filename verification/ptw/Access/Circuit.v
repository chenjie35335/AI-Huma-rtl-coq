From Coq Require Import List ZArith Bool PeanoNat.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
Local Open Scope Z_scope.
From HumaPtw.Access Require Export CircuitNotation.

Definition generated_module : @VModuleDecl SignalIds.vid := #[
module ptw_access (
  input logic [7:0] perm,
  input logic [1:0] access_type,
  input logic [1:0] eff_priv,
  input logic sum,
  input logic mxr,
  output logic allow);
  logic r;
  logic w;
  logic x;
  logic u;
  logic a;
  logic d;
  logic fail;
  always_comb
    begin
      r = perm[1];
      w = perm[2];
      x = perm[3];
      u = perm[4];
      a = perm[6];
      d = perm[7];
      fail = ((((((((access_type == 2'd0) && (!x)) || (((access_type == 2'd1) && (!r)) && (!(mxr && x)))) || ((access_type == 2'd2) && (!w))) || ((eff_priv == 2'd0) && (!u))) || (((eff_priv == 2'd1) && u) && ((access_type == 2'd0) || (!sum)))) || (!a)) || ((access_type == 2'd2) && (!d)));
      allow = (!fail);
    end
endmodule
].

Import ListNotations.
Definition generated_inputs : list SignalIds.vid := fst (getIOIds generated_module).
Definition generated_outputs : list SignalIds.vid := snd (getIOIds generated_module).
Definition generated_registers : list SignalIds.vid := [].
