From Coq Require Import List ZArith Bool PeanoNat Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaWireFrame HumaRefShape.
Import ListNotations.
#[local] Existing Instance HumaWireFrame.native_vids.
#[local] Existing Instance HumaWireFrame.native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Opaque bound ports_n count_n RV.generated_decls RV.settled_signals.
From Huma Require Import HumaRefEval HumaRead.
Require CheckerWithAction_Verification.
Module CV := CheckerWithAction_Verification.
Local Open Scope Z_scope.

Definition sample_pin (s : CV.Sample) :=
  wfind RV.generated_decls [] (fst (RV.sample_state (CV.sample_child_1077 s))) HMapEmpty.
Definition matching_width k w :=
  match nth_error RV.settled_signals k with
  | Some (RV.ScalarSignal j n) => Nat.eqb k j && Z.eqb w n && Nat.ltb k bound
  | _ => false
  end.

Lemma defined_bits value w :
  RV.bits_defined false w value = true ->
  exists v, 0 <= v < 2^w /\ value = bits w v.
Proof.
  destruct value as [[|[v width sign]| |]|]; try discriminate.
  cbn [RV.bits_defined szof snof zof]. rewrite !andb_true_iff, Z.eqb_eq, Bool.eqb_true_iff, Z.leb_le, Z.ltb_lt.
  intros [[[-> ->] A] B]. exists v. now split.
Qed.

Section Sample.
Context (children : CV.Children) (inputs regs : State) (s : CV.Sample).
Hypothesis H : CV.generated_sample children inputs regs s.

Lemma pin_defined k w :
  matching_width k w = true ->
  exists v, 0 <= v < 2^w /\ sample_pin s k = bits w v.
Proof.
  unfold matching_width.
  destruct (nth_error RV.settled_signals k) as [[j n|]|] eqn:E; try discriminate.
  rewrite !andb_true_iff, Nat.eqb_eq, Z.eqb_eq, Nat.ltb_lt.
  intros [[<- <-] L]. apply nth_error_In in E.
  destruct H as (_ & _ & _ & ci & cr & _ & _ & C & _).
  pose proof (proj1 (proj2 C)) as D.
  apply andb_true_iff in D as [_ D].
  pose proof (proj1 (forallb_forall _ _) D _ E) as B.
  apply defined_bits. unfold sample_pin, wfind, declfind. cbn [hpos].
  pose proof (reference_declared _ L) as N.
  destruct (haccessO RV.generated_decls k); [exact B|contradiction].
Qed.

Lemma pin_flag k :
  matching_width k 1 = true -> exists b, sample_pin s k = flag b.
Proof.
  intro E. destruct (pin_defined _ _ E) as [v [L V]].
  change (0 <= v < 2) in L.
  assert (v = 0 \/ v = 1) as [-> | ->] by lia; [exists false|exists true]; exact V.
Qed.
Theorem sample_ref_flags :
  exists irq first high,
    sample_pin s RC.w_takeInterrupt = flag irq /\
    sample_pin s RC.w_firstOK = flag first /\ sample_pin s RC.w_needHigh = flag high.
Proof.
  destruct (pin_flag RC.w_takeInterrupt eq_refl) as [i A].
  destruct (pin_flag RC.w_firstOK eq_refl) as [f B].
  destruct (pin_flag RC.w_needHigh eq_refl) as [h C].
  exists i,f,h. auto.
Qed.
Theorem sample_ref_operands :
  exists x y r1 r2,
    0 <= x < 32 /\ 0 <= y < 32 /\
    sample_pin s RC.w_io_commit_rs1Addr = bits 5 x /\
    sample_pin s RC.w_io_commit_rs2Addr = bits 5 y /\
    sample_pin s RC.w_io_commit_readRs1 = flag r1 /\
    sample_pin s RC.w_io_commit_readRs2 = flag r2.
Proof.
  destruct (pin_defined RC.w_io_commit_rs1Addr 5 eq_refl) as [x [A B]].
  destruct (pin_defined RC.w_io_commit_rs2Addr 5 eq_refl) as [y [C D]].
  destruct (pin_flag RC.w_io_commit_readRs1 eq_refl) as [r1 E].
  destruct (pin_flag RC.w_io_commit_readRs2 eq_refl) as [r2 F].
  exists x,y,r1,r2. exact (conj A (conj C (conj B (conj D (conj E F))))).
Qed.
End Sample.
Print Assumptions sample_ref_flags.
Print Assumptions sample_ref_operands.
