From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaGuard HumaWireFrame HumaWires HumaWireEval HumaSweep HumaSettled HumaPorts HumaAllWires.
Import ListNotations.
#[local] Existing Instance HumaWireFrame.native_vids.
#[local] Existing Instance HumaWireFrame.native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Opaque generated_decls observer_decls checker_bound internal_start.
From Huma Require Import HumaRefOutputs HumaRefInputs HumaRead HumaRefShape.
From Huma Require HumaRefChain HumaRefFields HumaRefEval.
Import CheckerWithAction_Circuit.
Local Opaque RV.generated_inputs RV.generated_decls ports_n bound connections_1077.
Definition input_link (j k : nat) :=
  Nat.ltb j ports_n && Nat.ltb k checker_bound &&
  existsb (Nat.eqb j) RV.generated_inputs &&
  match nth_error (bindings connections_1077) j with
  | Some (x,y) => Nat.eqb j x && Nat.eqb k y
  | None => false end.
Lemma input_member j k :
  input_link j k = true ->
  j < ports_n /\ k < checker_bound /\ In j RV.generated_inputs /\
  In (j,k) (bindings connections_1077).
Proof.
  unfold input_link. rewrite !andb_true_iff, !Nat.ltb_lt, existsb_exists.
  intros [[[A B] [i [I E]]] T]. apply Nat.eqb_eq in E. subst i.
  destruct (nth_error _ _) as [[x y]|] eqn:Q; [|discriminate].
  apply andb_true_iff in T as [X Y]. apply Nat.eqb_eq in X,Y. subst x y.
  exact (conj A (conj B (conj I (nth_error_In _ _ Q)))).
Qed.

Lemma reference_input_read (s : State) j v :
  j < ports_n -> hfind [HEltVid j] s = Some v ->
  wfind RV.generated_decls [] s HMapEmpty j = Sret v.
Proof.
  intros J V. assert (L : ports_n <= bound) by (apply Nat.leb_le; vm_compute; reflexivity).
  pose proof (HumaRefEval.reference_declared _ (Nat.lt_le_trans _ _ _ J L)) as N.
  unfold wfind, declfind. cbn [hpos]. destruct (haccessO RV.generated_decls j); [|contradiction].
  change (liftToSF (hfind [HEltVid j] s) TrsUndriven = (Sret v : trsOk State)). now rewrite V.
Qed.

Section Wires.
Context (children : Children) (inputs regs : State) (s : Sample).
Hypothesis Run : generated_sample children inputs regs s.
Lemma sample_input j k :
  input_link j k = true -> HumaRefFields.sample_pin s j = pin s k.
Proof.
  intro L. destruct (input_member j k L) as (J & K & O & P).
  destruct (checker_available _ _ (proj1 (proj2 Run)) K) as [v V].
  assert (R : sfind k (fst (sample_state s)) = Sret v).
  { unfold sfind. match goal with |- context [match ?q with Some _ => _ | None => _ end] =>
      assert (Y : q = Some v) by exact V; now rewrite Y end. }
  destruct Run as (_ & _ & _ & ci & cr & Ins & _ & C & _).
  destruct (many_transfer (fst (sample_state s)) RV.generated_inputs connections_1077
    HMapEmpty ci ports_check distinct_sources (ltac:(exact I)) Ins) as [S [_ T]].
  pose proof (T j k v P O
    (eq_trans (checker_read (fst (sample_state s)) k generated_decls (or_introl eq_refl) K) R)) as W.
  refine (eq_trans _ (eq_sym (eq_trans (checker_read (fst (sample_state s)) k observer_decls (or_intror eq_refl) K) R))).
  exact (reference_input_read _ _ _ J (HumaRefChain.reference_input _ _ _ _ _ _ C O J S W)).
Qed.

Lemma sample_valid_link :
  HumaRefFields.sample_pin s RC.w_io_valid = pin s w_specCore_io_valid.
Proof. apply sample_input. vm_compute. reflexivity. Qed.
Lemma sample_in_low :
  HumaRefFields.sample_pin s RC.w_io_fetch_0_data = pin s w_specCore_io_fetch_0_data.
Proof. apply sample_input. vm_compute. reflexivity. Qed.
Lemma sample_in_high :
  HumaRefFields.sample_pin s RC.w_io_fetch_1_data = pin s w_specCore_io_fetch_1_data.
Proof. apply sample_input. vm_compute. reflexivity. Qed.
End Wires.
Print Assumptions sample_valid_link.
