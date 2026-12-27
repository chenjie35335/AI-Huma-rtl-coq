From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutStqStaStage.

From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge
 HumaDutStqFastTypeQBSingleUnique HumaDutStqFastTypeQBSingleClosed HumaDutStqFastTypeQPlain
 HumaDutFrontRetired HumaDutMatchPath.
From Huma Require Import HumaDutRobDonePhysical HumaDutStqFastTypeQBWidthLatest
 HumaDutStqFastTypeQBWidthHistory HumaDutStqFastTypeQBWidthAccepted HumaDutStqFastTypeQBWidthOrigin
 HumaDutStqFastTypeQBUnited HumaDutWbRobRetained HumaDutStqFastTypeQOrigin.
Module NpcDeepStaTlbDispatchVA.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqFastTypeQBWidthHistory.
Lemma current init env s j i a b m p:DutTrace.legal init env s j ->
 StqFastTypeQPlain.no_atomic s j -> span env s j i a b ->
 (a<=m<j)%nat -> StqStaStage.member_port p -> trigger env s m p ->
 StqFastTypeQBWidthLatest.current env s j i a m p.
Proof.
 intros L N B M P T t k X st C E.
 destruct (le_lt_dec a (S t)) as [U|U];[exact U|exfalso].
 pose proof (FrontRetired.pending _ _ _ _ L N) as F.
 destruct (StqFastTypeQBSingleClosed.prior _ _ _ _ t k m p (RobPhysical.index (fst(s j)) i) a L ltac:(lia) ltac:(lia)
    N F P (proj1 T) X E (proj1 (proj2 (proj1 B)))) as (q&h&Q&B0&r&w&I&A).
 destruct r as [|r];[lia|].
 pose proof (WbRobRetained.prefix _ _ _ _ q L ltac:(lia)) as O.
 assert (N0:StqFastTypeQPlain.no_atomic s q) by (intros x y M2;apply N;lia).
 assert (F0:StqFastTypeQBUnited.pending env s q) by (intros x M2;apply F;lia).
 pose proof (StqFastTypeQBSingleClosed.history _ _ _ _ O N0 F0 h (S t) k B0) as Fresh.
 destruct (StqFastTypeQBSingleUnique.actual _ _ _ _ _ _ _ r w O N0 B0 Fresh ltac:(lia) A) as (P0&T0&u&V&Y).
 assert (u=t) by lia. subst u.
 exact (StqFastTypeQBSingleUnique.once _ _ _ _ _ r m w p (WbRobRetained.prefix _ _ _ _ m L ltac:(lia))
    ltac:(lia) P0 T0 P Y X).
Qed.
Theorem dispatch init env s j i a b m p:DutTrace.legal init env s j ->
 StqFastTypeQPlain.no_atomic s j -> span env s j i a b ->
 (a<=m<j)%nat -> StqStaStage.member_port p -> trigger env s m p -> links s j i m p ->
 exists t,S t=a /\ routed env s m p t b /\ StqFastTypeQOrigin.kind (fst(s a)) b=6.
Proof.
 intros L N B M P T X. pose proof (proj1 (proj2 B)) as A.
 pose proof (current _ _ _ _ _ _ _ _ _ L N B M P T) as C.
 pose proof (StqFastTypeQBWidthLatest.linked _ _ _ _ _ a m _ L (proj2 M) P X C) as Y.
 destruct (StqFastTypeQBWidthAccepted.exists_route _ _ _ m _ (MatchPath.earlier _ _ _ _ m L ltac:(lia))
    ltac:(lia) P (proj2 T)) as (t&k&G).
 destruct (StqFastTypeQBWidthOrigin.owner _ _ _ _ _ _ _ _ _ _ _ L N B (proj2 M) G (Y t k G)) as [U [V W]].
 subst a b. exists t. exact (conj eq_refl (conj G W)).
Qed.
End NpcDeepStaTlbDispatchVA.
