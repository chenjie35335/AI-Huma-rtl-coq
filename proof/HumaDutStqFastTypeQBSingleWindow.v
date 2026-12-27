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
From Huma Require Import HumaDutWbRobMask HumaDutGprOrigin HumaDutGprOriginCert
 HumaDutGprOriginMatch HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprOriginCommit HumaDutSqNextReplay HumaDutSqNextDispatch
 HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutMatchPipeEdge HumaDutMatchRoutes HumaDutMatchPath
 HumaDutMatchMux HumaDutMatchReplay HumaDutWbRobRest HumaDutWbRobCapture HumaDutStq
 HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutSqNextControl HumaDutSqNextPermit HumaDutMemReadyPermit
 HumaDutStqFastTypeOpen HumaDutStqFastTypeScPath HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins
 HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace HumaDutReadRoute.
From Huma Require Import HumaDutSqCursor HumaDutStqUpdate HumaDutSqNextCert HumaDutStqDataForward HumaDutArbMarks HumaDutStqDataPath HumaDutRobDoneTally.
Import Stq StqWrite.
From Huma Require Import HumaDutStqFastTypeQWait HumaDutStqFastTypeQOrigin HumaDutStqFastTypeQLink HumaDutNpcNextGates HumaDutNpcNextExpect HumaDutNpcNextCarry HumaDutNpcNextTable HumaDutNpcNextPort HumaDutWbRobCommit HumaDutSqNextWb HumaDutSqNextFields HumaDutSqNextEntries HumaDutStqFastTypeQEdge HumaDutRobDoneProgress.
From Huma Require Import HumaDutStqFastTypeQFall HumaDutStqFastTypeQSeen HumaDutStqFastTypeQIssue
 HumaDutStqFastTypeQGrant HumaDutStqFastTypeQAddress HumaDutStqFastTypeQDecoded HumaDutStqFastTypeQCursor
 HumaDutStqFastTypeQLife HumaDutStqFastTypeQTag HumaDutStqFastTypeQPlain HumaDutStqFastTypeQRank
 HumaDutStqFastTypeQSend HumaDutStqCommit HumaDutNpc HumaDutLdEnable HumaDutSqNextGeneration.
From Huma Require Import HumaDutStqFastTypeQOpEdge HumaDutStqFastTypeQOpLink HumaDutStqFastTypeQOwned.
From Huma Require Import HumaDutStqFastTypeQOpAccess HumaDutLdOwnerClass HumaDutRobDoneOffers.
From Huma Require Import HumaDutStqFastTypeQOpClass.
From Huma Require Import HumaDutStqFastTypeQReady HumaDutStqFastTypeQFree HumaDutMemReadyStore HumaDutMemReadyRing.
From Huma Require Import HumaDutStqFastTypeQSurvive HumaDutStqFastTypeQWalk.
From Huma Require Import HumaDutStqFastTypeQKeep HumaDutStqFastTypeQBalance.
From Huma Require Import HumaDutStqArray HumaDutStqFastTypeQAccount HumaDutStqFastTypeQExact.
From Huma Require Import HumaDutStqFastTypeQIdLayout.
From Huma Require Import HumaDutStqFastTypeQIdentity HumaDutStqFastTypeQPins.
From Huma Require Import HumaDutStqFastTypeQIdCert HumaDutStqFastTypeQHit HumaDutStqFastTypeQReverse.
From Huma Require Import HumaDutStqFastTypeQIdMux HumaDutStqFastTypeQOwners HumaDutRobDoneDispatch.
From Huma Require Import HumaDutStqFastTypeQRoom HumaDutRobDoneSend.
From Huma Require Import HumaDutStqFastTypeQIdUnique HumaDutStqFastTypeQIdMatrix.
From Huma Require HumaStoreChecker.
From Huma Require Import HumaDutStqFastTypeQIdOr.
From Huma Require Import HumaDutSqNextWbPins HumaDutStqArray HumaDutStqRead HumaDutSqWbd HumaDutReadTree.
From Huma Require Import HumaDutStqFastTypeQPendingCheck HumaDutStqFastTypeQPendingTools.
From Huma Require Import HumaDutStqFastTypeQPendingOne.
From Huma Require Import HumaDutStqFastTypeQPendingHistory HumaDutStqFastTypeQRewindHistory HumaDutStqFastTypeQRewind
 HumaDutStqFastTypeQWalk HumaDutStqFastTypeQWbPort HumaDutStqFastTypeQIdHistory HumaDutStqFastTypeQPulse HumaDutStqFastTypeQPeek
 HumaDutStqFastTypeQValid HumaDutStqFastTypeQVector.
From Huma Require Import HumaDutStqFastTypeQAck HumaDutStqFastTypeQBalance HumaDutRobDoneRecovery HumaDutRobDoneCapacity.
From Huma Require Import HumaDutStqFastTypeQFront HumaDutNpcNextPacket HumaDutNpcDeepLaunch HumaDutNpcDeepRelay
 HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextDispatch.
From Huma Require Import HumaDutStqFastTypeQBranch.
From Huma Require Import HumaDutStqFastTypeQLaunch HumaDutStqFastTypeQNoA HumaDutStqFastTypeLink
 HumaDutRobDoneStep HumaDutRobDoneOrigin HumaDutRobDoneSpan HumaDutRobDoneOccupancy HumaDutSqPrefix.
From Huma Require Import HumaDutStqFastTypeQRing HumaDutWbRobIngress.
From Huma Require Import HumaDutStqFastTypeQREdge.
From Huma Require Import HumaDutStqFastTypeQRAge HumaDutStqFastTypeQCredit HumaStore HumaDutSqGates.
From Huma Require Import HumaDutStqFastTypeQRCursor HumaDutRobDoneSurvival.
From Huma Require Import HumaDutStqFastTypeQRInventory HumaDutStqFastTypeQStep HumaDutStqFastTypeQFree.
From Huma Require Import HumaDutStqFastTypeQRKeep.
From Huma Require Import HumaDutStqFastTypeQRReady HumaDutStqFastTypeQClamp HumaDutStqFastTypeQPop
 HumaDutStqFastTypeQCursor.
From Huma Require Import HumaDutStqFastTypeQRReset.
From Huma Require Import HumaDutStqFastTypeQRShift HumaDutRobDoneGrant.
From Huma Require Import HumaDutStqFastTypeQRFlush HumaDutIrqWindow.
From Huma Require Import HumaDutStqFastTypeQRRepair.
From Huma Require Import HumaDutStqFastTypeQRAll HumaDutStqFastTypeQIdentity HumaDutStqFastTypeQIdOr.
From Huma Require Import HumaDutStqFastTypeQRHit.
From Huma Require Import HumaDutStqFastTypeQRWindow.
From Huma Require Import HumaDutStqFastTypeQRMap.
From Huma Require Import HumaDutStqFastTypeQROpen.
From Huma Require Import HumaDutStqFastTypeQRProof HumaDutStqFastTypeQCutPrefix HumaDutRobDoneRoom.
From Huma Require Import HumaDutStqFastTypeQCutClamp HumaDutStqFastTypeQCutRotate.
From Huma Require Import HumaDutStqFastTypeQCutMap HumaDutStqFastTypeQCutWires HumaDutStqFastTypeQCutPath.
From Huma Require Import HumaDutStqFastTypeQCutMux.
From Huma Require Import HumaDutStqFastTypeQCutAgree.
From Huma Require Import HumaDutStqFastTypeQCutProof.
From Huma Require Import HumaDutStqFastTypeQCutTag HumaDutStqFastTypeQBDispatch HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBCapture.
From Huma Require Import HumaDutStqFastTypeQBBirth .
From Huma Require Import HumaDutStqFastTypeQBTrace .
From Huma Require Import HumaDutStqFastTypeQBOrder .
From Huma Require Import HumaDutStqFastTypeQBSequence .
From Huma Require Import HumaDutStqFastTypeQBProtocol HumaDutStqFastTypeQBOrigin HumaDutStqFastTypeQBChronology HumaDutStqFastTypeQBTime HumaDutStqFastTypeQBPrefix.
From Huma Require Import HumaDutStqFastTypeQBDerived HumaDutStqFastTypeQBSpan HumaDutStqFastTypeQBNoKill HumaDutStqFastTypeQBNow HumaDutStqFastTypeQBNowEdge HumaDutStqFastTypeQBUnion HumaDutStqFastTypeQBSiblings.
From Huma Require Import HumaDutStqFastTypeQBKeep .
From Huma Require Import HumaDutStqFastTypeQBLife HumaDutStqFastTypeQBLaneOrder.
From Huma Require Import HumaDutStqFastTypeQBDispatchOrder HumaDutStqFastTypeQBSelection HumaDutStqFastTypeQBSlots.
From Huma Require Import HumaDutStqFastTypeQBGrantAt .
From Huma Require Import HumaDutStqFastTypeQBYounger HumaDutStqFastTypeQBCpEdge HumaDutStqFastTypeQBCpRead HumaDutStqFastTypeQBNonzero HumaDutStqFastTypeQBPositive.
From Huma Require Import HumaDutStqFastTypeQBCpStable .
From Huma Require Import HumaDutStqFastTypeQBCpOlder HumaDutNpcDeepTagOrder HumaDutWbRobEnqueue HumaDutRobDoneCapacity HumaDutRobDoneOccupancy HumaDutStqFastTypeQRAge HumaDutStqFastTypeQRing.
From Huma Require Import HumaDutStqFastTypeQBCpAge HumaDutStqFastTypeQRReady HumaDutStqFastTypeQRAll HumaDutStqFastTypeQRWindow.
From Huma Require Import HumaDutStqFastTypeQBCpQueue HumaDutStqFastTypeQRHit HumaDutStqFastTypeQRFlush HumaDutStqFastTypeQRShift HumaDutStqFastTypeQRKeep.
From Huma Require Import HumaDutStqFastTypeQBCpPaid HumaDutStqFastTypeQBCpFlush HumaDutStqFastTypeQBNowEdge HumaDutStqFastTypeQBSiblings.
From Huma Require Import HumaDutStqFastTypeQBPaidBirth HumaDutStqFastTypeQBalance HumaDutStqFastTypeQOwned HumaDutStqFastTypeQWalk HumaDutStqFastTypeQOpClass HumaDutStqFastTypeQRInventory HumaDutStqFastTypeQIssue HumaDutStqFastTypeQExact HumaDutStqFastTypeQCredit.
From Huma Require Import HumaDutStqFastTypeQBPaidCommit HumaDutStqFastTypeQBPaidBit HumaDutStqFastTypeQBReleaseEvent HumaDutStqFastTypeQBReleaseSpan HumaDutNpcDeepLifeGiven HumaDutNpcDeepTagHeld HumaDutStqFastTypeQBTagReplay HumaDutStqFastTypeQBReleasePins HumaDutStqFastTypeQBReleaseSrc HumaDutNpcDeepTagRelay HumaDutStqFastTypeQBPositive.
From Huma Require Import HumaDutStqFastTypeQBPaidOrder HumaDutStqFastTypeQBReleaseControl HumaDutNpcDeepTagUnited HumaDutStqFastTypeQBCpControl HumaDutStqFastTypeQBCpQueue HumaDutNpcDeepJalFront.
From Huma Require Import HumaDutStqFastTypeQBPaidResolve HumaDutRobDoneRetention HumaDutRobDoneAllocation HumaDutRobDoneBank HumaDutRobDoneProgress HumaDutRobDonePhysical HumaDutRobDoneHistory HumaDutStqFastTypeQLink HumaDutNpcDeepLifeWait HumaDutNpcDeepLifeWindow HumaDutNpcDeepTagOrder HumaDutStqFastTypeQRAge HumaDutStqFastTypeQBCpAge HumaDutRobDoneIndex HumaDutCsrIrq.
From Huma Require Import HumaDutStqFastTypeQBPaidResident HumaDutRobDoneGrant HumaDutReadRoute HumaDutNpcDeepLifeWait HumaDutNpcDeepLifeWindow.
From Huma Require Import HumaDutStqFastTypeQBPaidWindow HumaDutNpcDeepEpochEarlier HumaDutNpcDeepTagClaim HumaDutNpcDeepTagMarked HumaDutNpcDeepJointAlive HumaDutNpcDeepJointAll HumaDutNpcDeepJointLaunch HumaDutNpcNextPort HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcDeepLifeGiven HumaDutWbRobEnqueue.
From Huma Require Import HumaDutStqFastTypeQBPaidSeen HumaDutNpcDeepLifeAllocate HumaDutNpcDeepLifeCarry HumaDutNpcDeepJointKind HumaDutNpcDeepJointSilent HumaDutNpcNextDispatch HumaDutNpcNextPending HumaDutNpcNextExpect HumaDutWbRobEdge.
From Huma Require Import HumaDutStqFastTypeQBPaidPending .
From Huma Require Import HumaDutStqFastTypeQBPaidDeferred .
From Huma Require Import HumaDutStqFastTypeQBPaidControl HumaDutStqFastTypeQBRestorePrior HumaDutStqFastTypeQBUnited HumaDutRobDoneRecovery HumaDutNpcDeepLifeWait.
From Huma Require Import HumaDutStqFastTypeQBRestoreOwner .
From Huma Require Import HumaDutStqFastTypeQBRestoreControl HumaDutStqFastTypeQBPipeOrder HumaDutNpcDeepLifeGiven.
From Huma Require Import HumaDutStqFastTypeQBPipeHistory HumaDutStqFastTypeQBPipeType HumaDutStqFastTypeQBPositive HumaDutStqFastTypeQBSelection HumaDutStqFastTypeQBDecodeTag HumaDutStqFastTypeQBDecodePort HumaDutMatchPath HumaDutNpcNextExpect HumaDutWbRobEnqueue.
From Huma Require Import HumaDutStqFastTypeQBPipeControl HumaDutStqFastTypeQBPaidResident HumaDutStqFastTypeNormal HumaDutStqDataPort0 HumaDutStqDataMatch HumaDutStqDataHit HumaDutStqFastTypeQBPaidCommit.
From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadFire HumaDutNpcDeepGate HumaDutStqStaReg HumaDutStqStaStage HumaDutStqStaFields HumaDutStqStaRows HumaDutStqDataRows HumaDutStqDataSelect HumaDutStqDataHistory HumaDutStqDataSource HumaDutStqDataIssue HumaDutStqDataStage HumaDutStqStaHistory HumaDutStqStaWitness HumaDutStqFastCombined HumaDutStqFastMixed.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge HumaDutStqStaOrigin HumaDutStqStaResult HumaDutStqProtocol HumaDutStqDataVersion HumaDutLoadHistory HumaDutLoadAddress.
From Huma Require Import HumaDutStqFastTypeQBPayloadRoutes .
From Huma Require Import HumaDutStqFastTypeQBPayloadControl HumaDutPipelineExec HumaDutStqDataReg.
From Huma Require Import HumaDutStqFastTypeQBPayloadStd HumaDutStqFastTypeQBStdEdge HumaDutStqFastTypeQBStdIssue HumaDutStqFastTypeQBStdTree HumaDutStqFastTypeQBStdExpose HumaDutStqFastTypeQBStdSlots HumaDutReclaim.
From Huma Require Import HumaDutStqFastTypeQBStdNormal HumaDutStqFastTypeQBPayloadFinal.
From Huma Require Import HumaDutStqFastTypeQBStdControl HumaDutStqFastTypeQBReceipt HumaDutStqFastTypeQBPayloadFault HumaDutStqFastTypeQBPayloadValid HumaDutStqFastTypeQBPayloadNotify HumaDutStqFastTypeQBPayloadReady.
From Huma Require Import HumaDutStqFastTypeQBSuccess HumaDutStqFastTypeQBPayloadSeen.
From Huma Require Import HumaDutStqFastTypeQBDelivered .
From Huma Require Import HumaDutStqFastTypeQBReceiptControl HumaDutStqStaDeferred HumaDutStqStaRequest HumaDutStqArray HumaDutStqStaTrRows.
From Huma Require Import HumaDutStqFastTypeQBReplay HumaDutStqDataMatch HumaDutStqDataHit HumaDutStqFastTypeQBPayloadPins.
From Huma Require Import HumaDutStqFastTypeQBTarget .
From Huma Require Import HumaDutStqFastTypeQBChoice HumaDutStqStaRows HumaDutStqStaMux HumaDutStqStaHistory HumaDutStqStaMatch HumaDutStqStaPort0 HumaDutStqStaPort1 HumaDutStqStaPort2.
From Huma Require Import HumaDutStqFastTypeQBDirectPins HumaDutPclenFifoBus.
From Huma Require Import HumaDutStqFastTypeQBDirect HumaDutStqFastTypeQBPort.
From Huma Require Import HumaDutStqFastTypeQBSource .
From Huma Require Import HumaDutStqFastTypeQBSourceControl HumaDutStqFastTypeQBWidthWire HumaDutStqFastTypeQBWidthSent HumaDutStqFastTypeQBWidthHistory HumaDutStqFastTypeQBWidthRow HumaDutStqFastTypeQBWidthAccepted HumaDutStqFastTypeAmoCause HumaDutStqFastTypeAmoSlots HumaDutStqFastTypeAmoTree HumaDutStqFastTypeAmoBus HumaDutGprOrigin HumaDutGprOriginMatch HumaDutGprOriginLink HumaDutStqFastTypeQOrigin.
From Huma Require Import HumaDutStqFastTypeQBWidthOrigin HumaDutStqFastTypeQBWidthRank HumaDutStqFastTypeQBWidthCompact HumaDutStqFastTypeQBWidthOneHot HumaDutStqFastTypeQBWidthExclusive HumaDutStqFastTypeAmoEdge HumaDutStqFastTypeAmoWrite HumaDutStqFastTypeAmoIssue HumaDutStqFastTypeAmoCompact.
From Huma Require Import HumaDutStqFastTypeQBWidthUnique HumaDutMatchDiagTrace HumaDutRobDoneDispatch.
From Huma Require Import HumaDutStqFastTypeQBWidthTags HumaDutStqFastTypeQBWidthControl HumaDutStqFastTypeQBWidthValue.
From Huma Require Import HumaDutStqFastTypeQBWidthLatest HumaDutStqFastTypeQBSinglePort HumaDutStqFastTypeQBSingleOnce HumaDutStqFastTypeQBWidthCompact HumaDutStqFastTypeQBWidthAccepted HumaDutStqFastTypeQBWidthOrigin.
From Huma Require Import HumaDutStqFastTypeQBSingleUnique HumaDutStqFastTypeQBPayloadSeen HumaDutStqFastTypeQBSource HumaDutStqFastTypeQBDelivered.
From Huma Require Import HumaDutStqFastTypeQBSingleControl HumaDutStqFastTypeQBSingleLife HumaDutStqFastTypeQBSingleReady HumaDutStqFastTypeQBSingleRead HumaDutNpcDeepLifeWindow HumaDutNpcDeepLifeShort HumaDutNpcDeepLifeBudget HumaDutRobDoneProgress.
Module StqFastTypeQBSingleWindow.

Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqFastTypeQBWidthHistory
 StqFastTypeQBSingleControl StqFastTypeQBSingleUnique NpcDeepLifeWindow.
Local Opaque StqUpdate.port_at StqUpdate.all StqStaReplay.winner StqDataIssue.selected_port.
Definition safe (s:nat->IFF) t k m n :=
 NpcDeepLifeShort.short s (S t) m \/
 NpcDeepLifeBudget.bounded s (S t) m (RobEnqueue.rank (fst(s(S t))) k) \/
 (forall q,(S t<q<m)%nat -> holds (fst(s q)) n).
Lemma protect start env s m p t k n :
 DutTrace.legal start env s (S m) -> StqStaStage.member_port p ->
 routed env s m p t k -> RobDispatch.index (fst(s(S t))) k=Z.of_nat n ->
 safe s t k m n -> WbRobRetained.unallocated s (S(S t)) (S m) n.
Proof.
 intros L P (i&I&R&U&K&D) E B. pose proof (proj1 U) as T.
 pose proof (DutEdge.previous _ _ _ _ L) as O.
 destruct (Frame.at_edge _ _ _ _ O) as [d H].
 pose proof (StqFastTypeQBSingleRead.current _ _ _ _ H (proj1 (StqFastTypeAmoCause.index _ P)) I R) as V.
 pose proof (StqFastTypeQBSingleLife.duration _ _ _ _ _ _ O I U V) as Run.
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ (S t) O ltac:(lia))) as [f G].
 pose proof (proj1 (StqFastTypeQIssue.issue _ _ _ _ G K D)) as A.
 destruct (RobEnqueue.position _ _ G _ A) as [X Y].
 pose proof (eq_trans (eq_sym Y) E) as Z.
 assert (N:(n<128)%nat).
 { unfold RobEnqueue.target,RobProgress.address in Z.
   pose proof (Z.mod_pos_bound (RobCursor.head (fst(s(S t)))+(Done.count (fst(s(S t)))+RobEnqueue.rank (fst(s(S t))) k)) 128 ltac:(lia)). lia. }
 destruct B as [B|[B|B]].
 - exact (NpcDeepLifeBudget.protect _ _ _ _ _ _ _ L N Z Run (NpcDeepLifeShort.below _ _ _ _ _ _ O Run X B)).
 - exact (NpcDeepLifeBudget.protect _ _ _ _ _ _ _ L N Z Run B).
 - pose proof (proj1 (WbRobEnqueue.selected _ _ _ _ G N (conj A E))) as W.
   exact (proj2 (segment _ _ _ _ _ _ L T N W Run B)).
Qed.
Definition windows env s j i :=
 forall a b,span env s j i a b -> forall m p,(a<=m /\ S m<j)%nat -> sta env s j i (S m)=Some p ->
 forall t k,routed env s m p t k ->
 safe s t k m (RobPhysical.index (fst(s j)) i).
Theorem history start env s j i :
 DutTrace.legal start env s j -> windows env s j i -> StqFastTypeQBSingleControl.history env s j i.
Proof.
 intros L W a b B m p M X P T Z t k R st C E. unfold st in E.
 pose proof (protect _ _ _ m p t k _ (MatchPath.earlier _ _ _ _ (S m) L ltac:(lia)) P R E
    (W _ _ B _ _ M X _ _ R)) as U.
 destruct (le_lt_dec a (S t)) as [A|A];[exact A|].
 pose proof (proj1 (proj2 (proj1 B))) as Y.
 rewrite (U a ltac:(lia)) in Y. discriminate.
Qed.
End StqFastTypeQBSingleWindow.
