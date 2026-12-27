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
From Huma Require Import HumaDutStateNextExclusive HumaDutResultCheck HumaDutResult.
From Huma Require Import HumaDutCsrPathFreeChoice HumaDutCsrPathSnapSelect.
From Huma Require Import HumaDutCsrPathSnapPins HumaDutStateNextCount HumaDutStateNextCounter
 HumaDutStateNextBalance HumaDutStateNextCounterPort HumaDutStateNextReusedTag HumaDutStateNextPushIndex.
From Huma Require Import HumaDutCsrPathRefPins HumaDutRobDoneTally HumaDutRobDoneDispatch HumaDutRobDoneCursor HumaDutExDivTrace.
From Huma Require Import HumaDutCsrPathRefEdge HumaDutStateNextPushPayload HumaDutCsrPathFreeClaim.
From Huma Require Import HumaDutCsrPathRefVolume HumaDutCsrPathFreeBudget HumaDutCsrPathSnapRepair.
From Huma Require Import HumaDutCsrPathRefBudget HumaDutStqFastTypeQBUnited HumaDutStqFastTypeQPlain
 HumaDutCsrPathSnapInvariant HumaDutCsrPathExtraTag.
From Huma Require Import HumaDutCsrPathRefLocal HumaDutStateNextPoolHistory HumaDutStateNextPushEvent.
From Huma Require Import HumaDutCsrPathRefGap HumaDutCsrPathMarkerOrigin.
Module CsrPathRefSeed.
Import CsrPathRefEdge CsrPathRefVolume CsrPathMarkerOrigin CsrPathFreeClaim CsrPathRefGap.
Definition separated env s j:=
 forall i,(i<8)%nat -> alloc (fst(s j)) i=true ->
 let v:=Prf.preg (fst(s j)) i in
 forall p a q,provenance env s j i v p a -> StateNextPoolHistory.last env s a v p q ->
 guarded env s q j i v a.
Lemma empty init env s k i:DutTrace.legal init env s (S k) ->
 separated env s (S k) -> (i<8)%nat ->
 let st:=fst(s(S k)) in alloc st i=true -> Prf.preg st i<>0 ->
 refs st (Prf.preg st i) i=0.
Proof.
 intros L G I st A X. destruct (assigned _ _ _ _ _ L I A) as (p&a&q&P&B&V&D&R).
 assert (W:0<=Prf.preg st i<128) by exact (bitSlice_bounds 95 102 (word st (Dest.row i))).
 exact (CsrPathRefGap.zero _ _ _ q _ _ _ p a L (Nat.lt_le_incl _ _ (proj2 P)) B W X D R (G _ I A _ _ _ V D)).
Qed.
End CsrPathRefSeed.
