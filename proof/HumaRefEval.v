From Coq Require Import List ZArith Bool PeanoNat Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaWireFrame HumaRefShape.
Import ListNotations.
#[local] Existing Instance HumaWireFrame.native_vids.
#[local] Existing Instance HumaWireFrame.native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Opaque bound ports_n count_n RV.generated_decls RV.settled_signals.
From Huma Require Import HumaRefSupported HumaRefDecl.
Local Opaque assigns body vars internal external.

Lemma reference_declared k :
  k < bound -> haccessO RV.generated_decls k <> None.
Proof.
  intro L. assert (M : In k (declarations RV.generated_decls)).
  { rewrite (ref_domain only_drivers), in_seq. lia. }
  generalize dependent RV.generated_decls. intros [| | |fs] I; try contradiction.
  now apply haccessV_In.
Qed.

Lemma reference_read state k :
  RV.settled_defined state = true -> k < bound ->
  exists v, wfind RV.generated_decls [] state HMapEmpty k = Sret v.
Proof.
  intros H L.
  assert (M : In k scalar_ids).
  { rewrite (proj2 (consecutive_spec _ _ _ signal_structure)), in_seq. lia. }
  unfold scalar_ids in M. apply in_map_iff in M as [[i w|] [E M]].
  2: { subst k. exact (False_rect _ (Nat.lt_irrefl _ L)). }
  subst k. apply andb_true_iff in H as [_ H]. apply (proj1 (forallb_forall _ _) H) in M.
  cbn [RV.signal_defined] in M. unfold RV.bits_defined, sfind in M.
  pose proof (reference_declared i L) as N.
  unfold wfind, declfind. cbn [hpos]. destruct (haccessO RV.generated_decls i); [|contradiction].
  match type of M with context [match ?q with Some _ => _ | None => _ end] =>
    change (exists v, liftToSF q TrsUndriven = Sret v); destruct q; [eexists; reflexivity|discriminate] end.
Qed.

Lemma reference_eval state e :
  RV.settled_defined state = true -> supported_expr e = true ->
  exists v, evalExpr RV.generated_decls fmapEmpty [] state HMapEmpty e = Sret v.
Proof.
  intro S. revert e. fix IH 1. intros e H.
  destruct e; cbn [supported_expr evalExpr] in *; try discriminate; try (eexists; reflexivity).
  { apply Nat.ltb_lt in H. exact (reference_read state _ S H). }
  all: try match goal with
  | |- context [match ?tf with VSystemTfSigned => _ | _ => _ end] =>
     destruct tf; match type of H with context [match ?l with nil => _ | _ => _ end] =>
       destruct l as [|a [|b tl]]; try discriminate end
  end.
  all: repeat match goal with
    | H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?]
    end.
  all: repeat match goal with
    | V : supported_expr ?a = true |- _ =>
      let E := fresh in destruct (IH _ V) as [? E]; rewrite E; clear V
    end.
  all: eexists; reflexivity.
Qed.
