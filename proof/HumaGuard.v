(* The indices are in source assertion order. Read operands from the actual
   post-settling state of the generated checker, before the active clock edge. *)
From Coq Require Import List ZArith Bool PeanoNat.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
Require Export CheckerWithAction_Verification.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Instance native_vids : vid_t_c := {| vid_t := nat |}.
#[local] Instance native_vidops : vid_ops := {| vid_eq_dec := Nat.eq_dec |}.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.

Definition assertion_body :=
  match monitor_446 with
  | VStatementSeqBlock stmts =>
      match nth_error stmts 71 with
      | Some (VStatementSeqBlock body) => body
      | _ => []
      end
  | _ => []
  end.

Definition guarded_stmt (decls state : State) (st : @VStatementItem nat) : Prop :=
  match st with
  | VStatementCond g (Some (VStatementItemBlockingAssignNormal (VExprId _) e)) None =>
      forall guard value,
        evalExpr decls fmapEmpty nil state HMapEmpty g = Sret guard ->
        evalExpr decls fmapEmpty nil state HMapEmpty e = Sret value ->
        sz_is_zero (hbits guard) = false -> zof (hbits value) = 1
  | _ => False
  end.

Definition HumaGuarded (s : Sample) (i : nat) :=
  match nth_error assertion_body i with
  | Some st => guarded_stmt observer_decls (fst (sample_state s)) st
  | None => False
  end.

Definition HumaAllGuarded (s : Sample) :=
  forall i, (i < 71)%nat -> HumaGuarded s i.
