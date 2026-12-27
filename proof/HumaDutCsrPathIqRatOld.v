From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchExtract HumaDutMatchTree HumaDutStqWrite.

From Huma Require Import HumaDutTrapLogic HumaDutReclaim HumaDutReadRoute.

From Huma Require Import HumaDutSpecMap.

Import MatchTree.

From Huma Require Import HumaDutResultCheck HumaDutCsrPathOldLaunch.
From Huma Require Import HumaDutCsrPathWawPins.
From Huma Require Import HumaDutCsrPathWawSelect HumaDutCsrPathOldTree
 HumaDutCsrPathOldLookup HumaDutSpecMap.
From Huma Require Import HumaDutTrace HumaDutWbRobRetained HumaDutRobDoneEnqueue HumaDutSpecTimeline
 HumaDutCsrPathIqRatBranch HumaDutStqFastTypeQBDLatest HumaDutCsrPathWawMerge
 HumaDutCsrPathWawReady HumaDutStqFastTypeQBDEligible HumaDutStqFastTypeQBDVersion.
Module CsrPathIqRatOld.
Import CsrPathIqRatBranch StqFastTypeQBDVersion.
Definition newest st i j:=(j<i)%nat /\ earlier st i j=true /\
 forall h,(j<h<i)%nat -> earlier st i h=false.
Theorem bypass d st i :
 observed d st -> (i<8)%nat -> CsrPathOldLaunch.hit st i=true ->
 exists j,newest st i j /\ CsrPathOldLaunch.bypass st i=SpecTimeline.allocation st j.
Proof.
 intros H I X. destruct (CsrPathWawSelect.select _ _ H _ I X) as (j&J&A&F).
 exists j. split;[|exact (CsrPathWawMerge.result _ _ H _ _ I J A)].
 destruct (CsrPathWawSelect.vector _ _ H _ I X) as [B T].
 destruct (StqFastTypeQBDLatest.least _ (7-j)%nat B ltac:(lia) (eq_trans (eq_sym T) A)) as [Y Q].
 split;[exact J|]. split;[rewrite <- (lookup_bit _ _ H _ _ I J);exact Y|].
 intros h M. rewrite <- (lookup_bit _ _ H i h I ltac:(lia)). apply Q. lia.
Qed.
Lemma hit init env s t i p j :
 DutTrace.legal init env s (S t) -> RobEnqueue.active (fst(s(S t))) i ->
 CsrPathOldLaunch.window env s t i p -> (j<i)%nat ->
 let st:=fst(s p) in earlier st i j=SpecMap.hit st (CsrPathOldLookup.rd st i) j.
Proof.
 intros L A W J st. pose proof (proj1 A) as I. pose proof (proj1 W) as B.
 pose proof (CsrPathWawReady.ready _ _ _ _ _ _ L A W) as P.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ p L ltac:(lia))) as [d H].
 unfold earlier,SpecMap.hit.
 assert (Eq:flag st (id (CsrPathWawPins.producer j))=flag st (id (SpecMap.enable j))) by
   exact (StqFastTypeQBDEligible.firing _ st j H ltac:(lia) (proj1 (proj2 (proj2 W))) (CsrPathWawReady.earlier _ _ H _ _ I J P)).
 now rewrite Eq,Z.eqb_sym.
Qed.
Theorem old init env s t i p :
 DutTrace.legal init env s (S t) -> RobEnqueue.active (fst(s(S t))) i ->
 CsrPathOldLaunch.window env s t i p ->
 let st:=fst(s p) in let r:=CsrPathOldLookup.rd st i in
 0<r<33 -> CsrPathOldLaunch.old st i=read_at st i r.
Proof.
 intros L A W st r R. pose proof (proj1 A) as I. pose proof (proj1 W) as B.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ p L ltac:(lia))) as [d H].
 fold st in H. unfold CsrPathOldLaunch.old. destruct (CsrPathOldLaunch.hit st i) eqn:X.
 - destruct (bypass _ _ _ H I X) as (j&[M [J D]]&E).
   rewrite E. symmetry. refine (later st _ r j M _ _).
   + exact (eq_trans (eq_sym (hit _ _ _ _ _ _ _ L A W M)) J).
   + intros n N. exact (eq_trans (eq_sym (hit _ _ _ _ _ _ n L A W ltac:(lia))) (D n N)).
 - rewrite (CsrPathOldLookup.lookup _ _ _ H I R). symmetry. apply prior.
   intros j J. exact (eq_trans (eq_sym (hit _ _ _ _ _ _ _ L A W J)) (empty _ _ H _ I X _ J)).
Qed.
End CsrPathIqRatOld.
