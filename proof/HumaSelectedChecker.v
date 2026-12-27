(* Select any one of the original observer results without relying on
   correctness of other assertions.  All statements are still evaluated. *)
From Coq Require Import List ZArith PeanoNat Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaGuard HumaChecker.
Import ListNotations.
Local Open Scope nat_scope.
#[local] Existing Instance HumaChecker.native_vids.
#[local] Existing Instance HumaChecker.native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Opaque observer_decls.

(* The code generator emits a nonempty, right-associated conjunction. *)
Fixpoint row (s : Sample) (start n : nat) : Prop :=
  match n with
  | O => defined_at s start
  | S k => defined_at s start /\ row s (S start) k
  end.

Lemma row_read s start n i :
  row s start n -> i <= n -> defined_at s (start + i).
Proof.
  induction n as [|n IH] in start, i |- *.
  - intros H I. replace i with O by lia. now rewrite Nat.add_0_r.
  - intros [H R] I. destruct i as [|i]; [now rewrite Nat.add_0_r|].
    rewrite Nat.add_succ_r. apply (IH (S start) i R). lia.
Qed.

Lemma selected_defined s i :
  generated_monitors_defined s -> i < 71 -> defined_at s (first_slot + i).
Proof.
  intros H I. apply (row_read s first_slot 70 i); [exact H|lia].
Qed.

Theorem selected_checker_bridge s i :
  generated_monitors_defined s -> i < 71 -> HumaGuarded s i ->
  passed_at s (first_slot + i).
Proof.
  intros Defined I G.
  destruct (selected_defined s i Defined I) as (u & p & v & b & E & F & W & _).
  exists u, p, v, b. split; [exact E|]. split; [exact F|]. split; [exact W|].
  pose (wanted := fun k => k = first_slot + i).
  assert (Select : guarded_selection s wanted).
  { intros j _ Eq. unfold wanted in Eq. apply Nat.add_cancel_l in Eq. now subst j. }
  exact (read_one wanted first_slot u (first_slot+i) b
    (selected_monitor_is_good s wanted Select HMapEmpty ((u,p),v) Logic.I E) F eq_refl).
Qed.

Theorem selected_sample_bridge children inputs registers s i :
  generated_sample children inputs registers s -> i < 71 -> HumaGuarded s i ->
  passed_at s (first_slot + i).
Proof.
  intros (_ & _ & H & _). exact (selected_checker_bridge s i H).
Qed.
Print Assumptions selected_sample_bridge.
