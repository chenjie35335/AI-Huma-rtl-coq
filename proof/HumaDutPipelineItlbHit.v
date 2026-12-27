From Coq Require Import btauto.Btauto.
From Coq Require Import List ZArith Bool Lia PrimString.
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

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutReadRoute HumaDutArbBus HumaDutReadTree.
From Huma Require Import HumaDutPtwNextThreshold HumaDutPtwNextAddress HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextSelect.
From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutPtwNextPacked HumaDutPtwNextSelectCheck
  HumaDutWalkNextBarePhase HumaDutWalkNextBareIdle HumaDutPtwNextLookupRecords.
From Huma Require Import HumaDutPtwNextPpn HumaDutPtwNextResult HumaDutPtwNextPayload
  HumaDutPtwNextAligned HumaDutPtwNextObserved HumaDutPtwNextKeep HumaDutPtwNextValid
  HumaDutPtwNextPage HumaDutPtwNextDirect.
From Huma Require HumaWalkChecker.
From Huma Require Import HumaDutCsrIrq HumaDutPtwNextTranslated.
From Huma Require Import HumaDutPtwNextGate HumaDutPtwNextHit HumaDutPtwNextAccess HumaDutPtwNextPhysical.
From Huma Require HumaWalkChecker HumaPtw HumaPtwAccess.
From Huma Require Import HumaDutPtwNextRefFault.
From Huma Require Import HumaDutPtwNextHot HumaDutPtwNextCache HumaDutPtwNextLayout
  HumaDutPtwNextRows HumaDutPtwNextWays.
From Huma Require Import HumaDutPtwNextOneHot HumaDutPtwNextLineHistory HumaDutPtwNextRecent HumaDutPtwNextArray HumaDutPtwNextMask HumaDutPtwNextWrite HumaDutCapture HumaDutPtwNextCanonical.
From Huma Require Import HumaDutPipelineItlbGate.
Module PipelineItlbHit.
Import Bus PipelineItlbGate.
Lemma cell d st i:observed d st -> (i<64)%nat ->
 Z.testbit (ArbBus.val st PtwHot.hits) (Z.of_nat i)=true -> present st (Z.of_nat i)=true.
Proof.
 intros H I. pose proof (gate i I) as G. destruct (gates i) as [x y].
 destruct G as (A&B&C&D&F).
 rewrite <-(Reclaim.extract _ (Z.of_nat i) ltac:(lia)).
 pose proof (ArbBus.slice d st PtwHot.hits (Z.of_nat i) 1 (Some x) H (proj1 PtwHot.layout) ltac:(lia) ltac:(lia)
    ltac:(rewrite (proj2 PtwHot.layout);lia) A) as U.
 change (bitSlice (ArbBus.val st PtwHot.hits) (Z.of_nat i) (Z.of_nat i+1)=pick st 1 x) in U. rewrite U.
 pose proof (PtwNext.land _ _ H _ _ _ _ _ _ _ B (RobFlags.bit_at _ _ H _ C)
    (tap_bit _ _ H _ _ _ D)) as V.
 cbn [fst snd] in F,V. unfold pick at 1. rewrite F. change (flag st (key x)=true -> present st (Z.of_nat i)=true). rewrite (ReadRoute.bit_value _ _ _ _ V).
 intros M. pose proof (proj1 (andb_true_iff _ _) M) as P.
 unfold present. rewrite <-(Reclaim.extract _ (Z.of_nat i) ltac:(lia)). exact (proj1 P).
Qed.
Lemma selected d st q:observed d st -> PtwRows.hit st=Some q ->
 present st (PtwCache.idx q)=true.
Proof.
 intros H F. pose proof (proj1 (PtwLayout.member _ (PtwLayout.selected_in _ _ _ F))) as N.
 pose proof (PtwOneHot.marked _ _ _ F ltac:(lia)) as A.
 rewrite (proj1 (PtwHot.circuit _ _ H)),Z.land_spec in A. apply andb_true_iff in A.
 replace (PtwCache.idx q) with (Z.of_nat (Z.to_nat (PtwCache.idx q))) in * by lia.
 apply (cell _ _ (Z.to_nat (PtwCache.idx q)) H ltac:(lia)). exact (proj1 A).
Qed.
End PipelineItlbHit.
