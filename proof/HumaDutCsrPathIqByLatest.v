From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutStateNextFresh HumaDutStateNextInput HumaDutRobMask HumaDutExMulMask.
From Huma Require Import HumaDutStateNextGrant HumaDutWbRobMask.
From Huma Require Import HumaDutStateNextMuxTree HumaDutStateNextOnehot HumaDutStateNextMerge
 HumaDutStateNextMap HumaDutTrapLogic HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutStateNextPriority HumaDutStateNextChoose HumaDutMoveTree.
From Huma Require Import HumaDutSpecZero HumaDutSpecFlush HumaDutSpecTimeline HumaDutSpecCheckpoint
 HumaDutSpecAnchor HumaDutSpecMap HumaDutSpecLast HumaDutWbRobRetained.
From Huma Require Import HumaDutSpecBank0 HumaDutSpecChoose HumaDutSpecRegister HumaDutSpecRestore HumaDutSpecSnapshot HumaDutSpecClock HumaDutMoveSample HumaDutGprPermitPins HumaDutStateNextPriority.
Import StateNextMap MatchTree.
From Huma Require Import HumaDutSpecSavePins.
Import SpecSavePins.
From Huma Require Import HumaDutSpecSaveWires HumaDutSpecSavePort.
From Huma Require HumaStoreChecker.
From Huma Require Import HumaDutResult HumaDutResultCheck HumaDutCsrPathOldLaunch.
From Huma Require Import HumaDutCsrPathWawPins HumaDutStateNextExclusive.
From Huma Require Import HumaDutCsrPathWawSelect HumaDutCsrPathIqRawPins HumaDutSpecMap HumaDutMoveTree.
From Huma Require Import HumaDutCsrPathIqByPins HumaDutCsrPathIqRawChoose.
From Huma Require Import HumaDutCsrPathIqByMerge HumaDutCsrPathIqBySelect HumaDutCsrPathIqByBranch
 HumaDutCsrPathWawReady HumaDutStqFastTypeQBDLatest HumaDutStqFastTypeQBDEligible HumaDutStqFastTypeQBDSample.
Module CsrPathIqByLatest.
Import CsrPathIqRawPins CsrPathIqByPins CsrPathIqByBranch StateNextPriority StqFastTypeQBDSample StqFastTypeQBDEligible.
Lemma bypass d st i : observed d st -> (i<8)%nat -> flag st (id (control i))=true ->
 exists j,(j<i)%nat /\ earlier st i j=true /\ (forall h,(j<h<i)%nat -> earlier st i h=false) /\ 
 word st (id (w i 4))=SpecTimeline.allocation st j.
Proof.
 intros H I F. destruct (CsrPathIqBySelect.vector _ _ H _ I F) as [B V0].
 set (z:=contents st (bundle i)) in *.
 pose proof (proj1 (forallb_forall _ _) CsrPathWawSelect.cert (Z.to_nat z) ltac:(apply in_seq;lia)) as V.
 apply existsb_exists in V as (k&K&Y). apply in_seq in K. apply Z.eqb_eq in Y. rewrite Z2Nat.id in Y by lia.
 destruct (StqFastTypeQBDLatest.least z k B ltac:(lia) Y) as [P Q].
 assert (J:(7-k<i)%nat).
 { destruct (Nat.lt_ge_cases (7-k) i);[auto|].
   pose proof (CsrPathWawSelect.trailing st (bundle i) (Z.of_nat k) ltac:(rewrite (CsrPathIqRawChoose.bound _ I);lia)) as T. unfold z in P. congruence. }
 set (j:=(7-k)%nat) in *. assert (T:(7-j)%nat=k) by (unfold j;lia).
 exists j. split;[exact J|]. split;[rewrite <- (lookup_bit _ _ H _ _ I J),T;exact P|].
 split.
 - intros h M. rewrite <- (lookup_bit _ _ H i h I ltac:(lia)). apply Q. unfold j in *;lia.
 - apply (CsrPathIqByMerge.result _ _ H _ _ I J). rewrite T. exact (eq_trans V0 Y).
Qed.
Theorem hit init env s a i r p j:
 DutTrace.legal init env s a -> RobEnqueue.active (fst(s a)) i ->
 sampling env s a i r p -> (j<i)%nat ->
 let st:=fst(s p) in CsrPathIqByBranch.earlier st i j=SpecMap.hit st (address st i) j.
Proof.
 intros L A W J st. pose proof (proj1 A) as I. pose proof (proj1 W) as B.
 destruct a;[lia|]. pose proof (ready _ _ _ _ _ _ _ L A W) as P.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ p L ltac:(lia))) as [d H].
 unfold CsrPathIqByBranch.earlier,SpecMap.hit.
 pose proof (firing _ st j H ltac:(lia) (proj1 (proj2 (proj2 W))) (CsrPathWawReady.earlier _ _ H _ _ I J P)) as X.
 change (flag st (id (CsrPathWawPins.producer j))=flag st (id (SpecMap.enable j))) in X. rewrite X.
 now rewrite Z.eqb_sym.
Qed.
End CsrPathIqByLatest.
