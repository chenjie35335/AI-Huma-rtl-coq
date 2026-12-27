From Coq Require Import List ZArith Bool PeanoNat.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaGuard.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Instance native_vids : vid_t_c := {| vid_t := nat |}.
#[local] Instance native_vidops : vid_ops := {| vid_eq_dec := Nat.eq_dec |}.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.

(* Compare the actual table built by VerilRocq and the extended observer table.
   All scalar signals precede the monitor fields. This closed computation is
   deliberately isolated from proofs which instantiate the evaluator. *)
Definition checker_bound := N.to_nat 1077%N.
Definition keys (d : State) := match d with HMapStr fields => map fst fields | _ => [] end.
Definition settled_ids := map (fun s => match s with ScalarSignal i _ => i | _ => checker_bound end) settled_signals.
Fixpoint sequential (ids : list nat) (j : nat) : bool :=
  match ids with
  | [] => Nat.eqb j checker_bound
  | i :: rest => Nat.eqb i j && sequential rest (S j)
  end.
Lemma keys_checked :
  sequential settled_ids O &&
  sequential (keys generated_decls) O &&
  sequential (firstn checker_bound (keys observer_decls)) O = true.
Proof. vm_compute. reflexivity. Qed.
