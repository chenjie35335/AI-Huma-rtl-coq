From Coq Require Import List ZArith Bool Lia PrimString Permutation.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutInitial HumaDutInitialSweep HumaDutInitialBoot HumaDutInitialOrder
 HumaDutDivChecks HumaDutDivTotal HumaDutInputState HumaDutEdge HumaDutFrame.
From Huma Require Import HumaDutInitialPass HumaDutEdgeState.
From Huma Require Import HumaDutRun HumaDutEnvironment.
Module DutDeterministic.
Section Fixed.
Variables (T:Type) (f:T->trsOk T).
Lemma tail a b c : chain a f c -> f a=Sret b -> a=c \/ chain b f c.
Proof.
 intros C E. induction C as [|x y C IH S];[now left|right].
 destruct IH as [<-|K].
 - rewrite S in E. injection E as ->. constructor.
 - exact (chain_step K S).
Qed.
Lemma common a b c : chain a f b -> chain a f c ->
 chain b f c \/ chain c f b.
Proof.
 intros B C. induction B as [|x y B IH S];[now left|].
 destruct IH as [V|V].
 - destruct (tail _ _ _ V S) as [->|H];[right;exact (chain_step (chain_bottom c f) S)|now left].
 - right. exact (chain_step V S).
Qed.
Lemma stuck a b : chain a f b -> f a=Sret a -> a=b.
Proof.
 intros C E. induction C as [|x y C IH S];[reflexivity|].
 subst x. congruence.
Qed.
Lemma unique a b c : LFP a f b -> LFP a f c -> b=c.
Proof.
 intros [B Y] [C Z]. destruct (common _ _ _ B C) as [V|V].
 - exact (stuck _ _ V Y).
 - exact (eq_sym (stuck _ _ V Z)).
Qed.
End Fixed.
Lemma same start env s t k :
 DutTrace.legal start env s k -> DutTrace.legal start env t k ->
 forall j,(j<=k)%nat -> s j=t j.
Proof.
 intros (m & ins & outs & rows & M & I & O1 & R & _ & _ & A)
   (m' & ins' & outs' & rows' & M' & I' & O' & R' & _ & _ & B).
 rewrite M in M'. rewrite I in I'. rewrite O1 in O'. rewrite R in R'.
 injection M' as <-. injection I' as <-. injection O' as <-. injection R' as <-.
 assert (P:forall j,(j<=k)%nat ->
  DutTrace.state_at rows start s j=DutTrace.state_at rows start t j /\ s j=t j).
 { intro j. induction j as [|j IH];intro J.
   - split;[reflexivity|].
     exact (unique _ _ _ _ _ (proj1 (proj1 (proj2 (A O J)))) (proj1 (proj1 (proj2 (B O J))))).
   - destruct (IH ltac:(lia)) as [U V].
     assert (K:DutTrace.state_at rows start s (S j)=DutTrace.state_at rows start t (S j)).
     { cbn [DutTrace.state_at]. now rewrite U,V. }
     split;[exact K|].
     pose proof (proj1 (proj1 (proj2 (A _ J)))) as X. rewrite K in X.
     exact (unique _ _ _ _ _ X (proj1 (proj1 (proj2 (B _ J))))). }
 intros j J. exact (proj2 (P j J)).
Qed.
Theorem characterization : DutRun.advances ->
 forall start env,exists trace,forall k,
 (DutEnvironment.admissible start env k <-> DutTrace.legal start env trace k) /\
 (forall other,DutTrace.legal start env other k ->
    forall j,(j<=k)%nat -> other j=trace j).
Proof.
 intros A start env. destruct (DutEnvironment.exact_inputs A start env) as [t H].
 exists t. intro k. split;[symmetry;apply H|]. intros s L.
 exact (same _ _ _ _ k L (proj2 (H k) (DutEnvironment.necessary _ _ _ _ L))).
Qed.
End DutDeterministic.
