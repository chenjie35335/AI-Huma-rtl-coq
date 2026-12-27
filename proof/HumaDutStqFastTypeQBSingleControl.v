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
Module StqFastTypeQBSingleControl.

Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqFastTypeQBPayloadValid StqFastTypeQBPayloadSeen
 StqFastTypeQBDelivered StqFastTypeQBSingleUnique StqFastTypeQBWidthLatest StqFastTypeQBPayloadFault
 StqFastTypeQBPayloadFinal StqFastTypeQBSourceControl.
Local Opaque StqUpdate.port_at StqUpdate.all StqStaReplay.winner StqDataIssue.selected_port.
Lemma reached start env s j i a b u :
 DutTrace.legal start env s j -> span env s j i a b -> (a<u<=j)%nat ->
 let q:=qid s j i in
 (available (fst (s u)) q 21=true <-> StqFastTypeQBPayloadControl.present (sta env s j i) a u).
Proof.
 intros L B U q. unfold qid in q. pose proof (proj1 (held _ _ _ _ _ _ _ L B)) as Q. fold q in Q.
 destruct B as [C [A [W G]]]. fold q in W,G.
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ a L ltac:(lia))) as [d H].
 assert (R:SqNextControl.fresh (fst (s a)) q=true).
 { apply (proj2 (StqFastTypeQExact.every _ _ H q Q)). exists b. split;[exact W|].
   intros k K. exact (StqFastTypeQExact.unique _ _ _ _ W K). }
 pose proof (StqFastTypeQBPayloadValid.step _ _ _ _ q (MatchPath.earlier _ _ _ _ (S a) L ltac:(lia)) Q) as [X Y].
 unfold StqFastTypeQBPayloadValid.more in X,Y. rewrite R in X,Y.
 refine (accumulated _ (fun t=>available (fst (s t)) q 21) a u ltac:(lia) X _).
   intros t T. rewrite (proj1 (StqFastTypeQBPayloadValid.step _ _ _ t q (MatchPath.earlier _ _ _ _ (S t) L ltac:(lia)) Q)).
   unfold StqFastTypeQBPayloadValid.more. rewrite (proj2 (proj2 (G t ltac:(lia))) ltac:(lia)),
     (sta_route _ _ _ _ q (MatchPath.earlier _ _ _ _ t L ltac:(lia)) Q). reflexivity.
Qed.
Theorem stable start env s j i a b :
 DutTrace.legal start env s j -> StqFastTypeQPlain.no_atomic s j ->
 span env s j i a b -> fresh env s j i a -> intact env s j i a.
Proof.
 intros L N B F m v R t T.
 destruct (StqFastTypeQBSource.covered _ _ _ _ _ _ _ L B m v R) as [V|W];
  pose proof (proj1 R) as M.
 - destruct (proj1 (reached _ _ _ _ _ _ _ (S m) L B ltac:(lia)) V) as (r&p&I&W).
   exact (single _ _ _ _ _ _ _ r p L N B F ltac:(lia) W t ltac:(lia)).
 - destruct (sta env s j i (S m)) as [p|] eqn:Y;[|contradiction].
   exact (single _ _ _ _ _ _ _ (S m) p L N B F ltac:(lia) Y t T).
Qed.
Definition history env s j i :=
 forall a b,span env s j i a b -> fresh env s j i a.
Definition inputs env s j i x :=
 fault (fst (s j)) (qid s j i)=false /\
 (physical (fst (s j)) (qid s j i)=true \/ retained env s j i \/ history env s j i) /\
 forall a b,span env s j i a b ->
 (StqFastTypeQBWidthLatest.address env s j i a \/ address_input env s j i a x) /\ StqFastTypeQBStdControl.producer env s j i a x.
Theorem transfer start env s j i x :
 DutTrace.legal start env s j -> StqFastTypeQPlain.no_atomic s j ->
 inputs env s j i x -> StqFastTypeQBWidthLatest.inputs env s j i x.
Proof.
 intros L N [Y [K G]]. split;[exact Y|]. split;[|exact G].
 destruct K as [P|[A|A]];[left;exact P|right;exact A|right].
 intros a b B. exact (stable _ _ _ _ _ _ _ L N B (A a b B)).
Qed.
Theorem reduce start env s j i x :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 LdEnable.trap (fst (s j))=false ->
 StqProtocol.stores (LoadHistory.key (MatchReplay.dispatched s j i))=true ->
 (i<8)%nat -> MatchReplay.dispatched s j i=x ->
 inputs env s j i x -> StqFastTypeQBPayloadControl.packet env s j i x.
Proof.
 intros L E N F T S0 I D U.
 exact (StqFastTypeQBWidthLatest.reduce _ _ _ _ _ x L E N F T S0 I D
   (transfer _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) N U)).
Qed.
Definition sources env s j i x :=
 fault (fst (s j)) (qid s j i)=false /\ history env s j i /\
 forall a b,span env s j i a b ->
 (forall m p,last (sta env s j i) a j m p -> StqStaStage.member_port p ->
 trigger env s m p -> links s j i m p -> resolved env s j i m) /\ StqFastTypeQBStdControl.producer env s j i a x.
Theorem from_sources env s j i x : sources env s j i x -> inputs env s j i x.
Proof.
 intros [Y [K G]]. split;[exact Y|]. split;[right;right;exact K|].
 intros a b B. destruct (G _ _ B) as [A Z]. split;[|exact Z].
 left. intros m p M P T W.
 exact (conj (K a b B m p (proj1 M) (proj1 (proj2 M)) P T W) (A m p M P T W)).
Qed.
End StqFastTypeQBSingleControl.
