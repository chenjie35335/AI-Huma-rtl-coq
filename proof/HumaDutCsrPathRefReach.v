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
From Huma Require Import HumaDutCsrPathRefSeed HumaDutCsrPathLimitArrival HumaDutCsrPathOldRelease.
From Huma Require Import HumaDutCsrPathRefBound.
From Huma Require Import HumaDutCsrPathRefConserve HumaDutCsrPathRefInvariant.
Module CsrPathRefReach.
Import CsrPathRefSeed CsrPathRefBound WbRobRetained.
Definition guards env s k:=
 forall j,(0<j<k)%nat -> ExDivTrace.rst env j=true ->
 separated env s j /\ aligned env s j.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (k:nat).
Hypothesis L:DutTrace.legal init env s k.
Hypothesis N:StqFastTypeQPlain.no_atomic s k.
Hypothesis A:StqFastTypeQBUnited.pending env s k.
Lemma established:guards env s k -> CsrPathRefConserve.safe env s k.
Proof.
 intro G. intros j. induction j as [j IH] using lt_wf_ind. intros J R.
 destruct j as [|j];[lia|]. destruct (G _ J R) as [D U].
 pose proof (prefix _ _ _ _ (S j) L ltac:(lia)) as P.
 assert (Q:CsrPathRefConserve.safe env s (S j)).
 { intros t H. apply IH;lia. }
 pose proof (CsrPathSnapRepair.retiring _ _ _ _ P ltac:(intros a i B;apply N;lia)
   ltac:(intros t B;apply A;lia) (CsrPathRefConserve.sufficient _ _ _ _ P Q)) as B.
 split.
 - exact (CsrPathRefBound.fresh _ _ _ _ P D B).
 - intros v V. exact (CsrPathRefBound.high _ _ _ _ P D B U v V 8 ltac:(lia)).
Qed.
Definition budget:=CsrPathRefInvariant.budget env s k \/ CsrPathRefConserve.safe env s k \/ guards env s k.
Lemma sufficient:budget -> CsrPathSnapRepair.balanced env s k.
Proof.
 intros [B|B];[exact (CsrPathRefInvariant.sufficient _ _ _ _ L N A B)|].
 apply (CsrPathRefConserve.sufficient _ _ _ _ L).
 destruct B as [B|B];[exact B|exact (established B)].
Qed.
End Run.
Theorem retiring init env s j:DutTrace.legal init env s (S j) ->
 StqFastTypeQPlain.no_atomic s (S j) -> StqFastTypeQBUnited.pending env s (S j) ->
 budget env s (S j) -> CsrPathExtraTag.retiring (fst(s (S j))).
Proof.
 intros L N A G. exact (CsrPathSnapRepair.retiring _ _ _ _ L N A (sufficient _ _ _ _ L N A G)).
Qed.
End CsrPathRefReach.
