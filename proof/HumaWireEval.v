From Coq Require Import List ZArith Bool PeanoNat Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaGuard.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Instance native_vids : vid_t_c := {| vid_t := nat |}.
#[local] Instance native_vidops : vid_ops := {| vid_eq_dec := Nat.eq_dec |}.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
From Huma Require Import HumaWires.
Local Opaque observer_decls generated_decls settled_signals checker_bound.

Lemma sequential_contains ids start k :
  sequential ids start = true -> (start <= k < checker_bound)%nat -> In k ids.
Proof.
  revert start. induction ids as [|x xs IH]; intros j C [L R].
  - apply Nat.eqb_eq in C. subst. exact (False_rect _ (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ R L))).
  - apply andb_true_iff in C as [J C]. apply Nat.eqb_eq in J. subst x.
    destruct (Nat.eq_dec j k); [now left|]. right. apply (IH (S j) C).
    split; [lia|assumption].
Qed.

Lemma checker_declared d k :
  (d = generated_decls \/ d = observer_decls) -> (k < checker_bound)%nat ->
  haccessO d k <> None.
Proof.
  intros D L. pose proof keys_checked as H.
  destruct (proj1 (andb_true_iff _ _) H) as [C B]. destruct (proj1 (andb_true_iff _ _) C) as [_ A].
  assert (K : In k (keys d)).
  { destruct D as [->| ->].
    - exact (sequential_contains _ _ _ A (conj (Nat.le_0_l _) L)).
    - rewrite <- (firstn_skipn checker_bound (keys observer_decls)).
      apply in_or_app. left. exact (sequential_contains _ _ _ B (conj (Nat.le_0_l _) L)). }
  destruct d; try contradiction. now apply haccessV_In.
Qed.

Lemma checker_available state k :
  settled_defined state = true -> (k < checker_bound)%nat ->
  exists v, hfind [HEltVid k] state = Some v.
Proof.
  intros H L. pose proof keys_checked as K.
  destruct (proj1 (andb_true_iff _ _) K) as [C _]. destruct (proj1 (andb_true_iff _ _) C) as [A _].
  pose proof (sequential_contains _ _ _ A (conj (Nat.le_0_l _) L)) as M.
  unfold settled_ids in M. apply in_map_iff in M as [[i w|] [E M]].
  2: { subst k. exact (False_rect _ (Nat.lt_irrefl _ L)). }
  subst k. apply andb_true_iff in H as [_ H]. apply (proj1 (forallb_forall _ _) H) in M.
  cbn [signal_defined] in M. unfold bits_defined, sfind in M.
  destruct (hfind _ _) as [v|]; [eauto|discriminate].
Qed.

Lemma checker_read state k d :
  (d = generated_decls \/ d = observer_decls) -> (k < checker_bound)%nat ->
  wfind d [] state HMapEmpty k = sfind k state.
Proof.
  intros D L. pose proof (checker_declared d k D L) as N.
  unfold wfind, declfind, sfind. cbn [hpos]. destruct (haccessO d k); [|contradiction].
  change (liftToSF (hfind [HEltVid k] state) TrsUndriven = sfind k state). unfold sfind. destruct (hfind _ _); reflexivity.
Qed.

Fixpoint supported (e : @VExpr nat) : bool :=
  match e with
  | VExprId k => Nat.ltb k checker_bound
  | VExprPriLiteral _ => true
  | VExprBinOp _ a b | VExprCast a b => supported a && supported b
  | VExprUniOp _ a | VExprSystemTfCall _ [a] => supported a
  | VExprCond a b c => supported a && supported b && supported c
  | _ => false
  end.

Lemma checker_eval state e :
  settled_defined state = true -> supported e = true ->
  exists v,
    evalExpr generated_decls fmapEmpty [] state HMapEmpty e = Sret v /\
    evalExpr observer_decls fmapEmpty [] state HMapEmpty e = Sret v.
Proof.
  intro S. revert e. fix IH 1. intros e H.
  destruct e; cbn [supported evalExpr] in *; try discriminate; try (eexists; split; reflexivity).
  { apply Nat.ltb_lt in H. destruct (checker_available state _ S H) as [v E].
    exists v. split; rewrite checker_read; [unfold sfind; rewrite E; reflexivity | left; reflexivity | exact H | unfold sfind; rewrite E; reflexivity | right; reflexivity | exact H]. }
  all: try match goal with
  | |- context [match ?tf with VSystemTfSigned => _ | _ => _ end] =>
     destruct tf; match type of H with context [match ?l with nil => _ | _ => _ end] =>
       destruct l as [|a [|b tl]]; try discriminate end
  end.
  all: repeat match goal with
    | H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?]
    end.
  all: repeat match goal with
    | V : supported ?a = true |- _ =>
      let E := fresh in let F := fresh in destruct (IH _ V) as [? [E F]]; rewrite E,F; clear V
    end.
  all: eexists; split; reflexivity.
Qed.
