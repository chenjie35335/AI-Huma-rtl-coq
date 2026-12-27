From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaGuard HumaWireFrame HumaWires HumaWireEval HumaSweep HumaSettled HumaPorts HumaAllWires.
Import ListNotations.
#[local] Existing Instance HumaWireFrame.native_vids.
#[local] Existing Instance HumaWireFrame.native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Opaque generated_decls observer_decls checker_bound internal_start.
From Huma Require Import HumaRefInstance HumaRefOutputs HumaRead.
From Huma Require HumaRefShape HumaRefEval HumaRefFields.
Import CheckerWithAction_Circuit.
Module RC := RiscvTrans_Circuit.
Local Opaque RV.generated_decls RV.generated_outputs HumaRefShape.bound connections_1077.
Definition output_link (j k : nat) :=
  Nat.ltb j HumaRefShape.bound && Nat.ltb k checker_bound &&
  existsb (Nat.eqb j) RV.generated_outputs &&
  match nth_error (bindings connections_1077) j with
  | Some (x,y) => Nat.eqb j x && Nat.eqb k y
  | None => false end.
Lemma output_member j k :
  output_link j k = true ->
  j < HumaRefShape.bound /\ k < checker_bound /\ In j RV.generated_outputs /\
  In (j,k) (bindings connections_1077).
Proof.
  unfold output_link. rewrite !andb_true_iff, !Nat.ltb_lt, existsb_exists.
  intros [[[A B] [i [I E]]] T]. apply Nat.eqb_eq in E. subst i.
  destruct (nth_error _ _) as [[x y]|] eqn:Q; [|discriminate].
  apply andb_true_iff in T as [X Y]. apply Nat.eqb_eq in X,Y. subst x y.
  exact (conj A (conj B (conj I (nth_error_In _ _ Q)))).
Qed.

Lemma fixed_field (s u : State) k v :
  HMapStrEmpty s -> HMapStrEmpty u -> hmergeR s u = s ->
  haccessO u k = Some v -> hfind [HEltVid k] s = Some v.
Proof.
  intros S U E V. rewrite <- E, hmergeR_hfind by assumption.
  assert (A : hfind [HEltVid k] u = Some v).
  { cbn [hfind hmove]. rewrite V. reflexivity. }
  now rewrite A.
Qed.

Lemma raw_ref (s : State) j :
  RV.settled_defined s = true -> j < HumaRefShape.bound ->
  exists v, haccessO s j = Some v /\ wfind RV.generated_decls [] s HMapEmpty j = Sret v.
Proof.
  intros S J. destruct (HumaRefEval.reference_read s j S J) as [v E]. exists v. split; [|exact E].
  unfold wfind, declfind in E. cbn [hpos] in E.
  destruct (haccessO RV.generated_decls j); [|discriminate].
  change (liftToSF (hfind [HEltVid j] s) TrsUndriven = (Sret v : trsOk State)) in E.
  cbn [hfind hmove] in E. destruct (haccessO s j); now inversion E.
Qed.

Section Wires.
Context (children : Children) (inputs regs : State) (s : Sample).
Hypothesis Run : generated_sample children inputs regs s.
Lemma sample_output j k :
  output_link j k = true -> pin s k = HumaRefFields.sample_pin s j.
Proof.
  intro L. destruct (output_member j k L) as (J & K & O & P).
  destruct (outputs_stable _ _ _ _ Run) as [u [[U [_ A]] F]].
  assert (R : RV.settled_defined (ref_snapshot s) = true).
  { destruct Run as (_ & _ & _ & ci & cr & _ & _ & C & _). exact (proj1 (proj2 C)). }
  destruct (raw_ref _ _ R J) as [v [V E]].
  assert (W : haccessO u k = Some v).
  { apply (A _ _ _ P O). exact (eq_trans (filtered_key _ _ _ O) V). }
  pose proof (fixed_field _ _ _ _ (shape_flat _ (proj1 (proj2 Run))) U F W) as D.
  refine (eq_trans _ (eq_sym E)).
  refine (eq_trans (checker_read (fst (sample_state s)) k observer_decls (or_intror eq_refl) K) _).
  unfold sfind. match goal with |- context [match ?q with Some _ => _ | None => _ end] =>
    assert (Y : q = Some v) by exact D; now rewrite Y end.
Qed.

Lemma sample_out_r1 : pin s w_specCore_io_commit_readRs1 = HumaRefFields.sample_pin s RC.w_io_commit_readRs1.
Proof. apply sample_output. vm_compute. reflexivity. Qed.
Lemma sample_out_r2 : pin s w_specCore_io_commit_readRs2 = HumaRefFields.sample_pin s RC.w_io_commit_readRs2.
Proof. apply sample_output. vm_compute. reflexivity. Qed.
Lemma sample_out_a1 : pin s w_specCore_io_commit_rs1Addr = HumaRefFields.sample_pin s RC.w_io_commit_rs1Addr.
Proof. apply sample_output. vm_compute. reflexivity. Qed.
Lemma sample_out_a2 : pin s w_specCore_io_commit_rs2Addr = HumaRefFields.sample_pin s RC.w_io_commit_rs2Addr.
Proof. apply sample_output. vm_compute. reflexivity. Qed.
Lemma sample_out_low : pin s w_specCore_io_fetch_0_valid = HumaRefFields.sample_pin s RC.w_io_fetch_0_valid.
Proof. apply sample_output. vm_compute. reflexivity. Qed.
Lemma sample_out_high : pin s w_specCore_io_fetch_1_valid = HumaRefFields.sample_pin s RC.w_io_fetch_1_valid.
Proof. apply sample_output. vm_compute. reflexivity. Qed.
End Wires.
Print Assumptions sample_out_r1.
