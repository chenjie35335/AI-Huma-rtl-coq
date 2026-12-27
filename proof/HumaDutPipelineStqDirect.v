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
From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutNpcDeepGate HumaDutStqStaReg HumaDutStqStaStage HumaDutStqStaFields HumaDutStqStaRows HumaDutStqDataRows HumaDutStqDataSelect HumaDutStqDataHistory HumaDutStqDataSource HumaDutStqDataIssue HumaDutStqDataStage HumaDutStqStaHistory HumaDutStqStaWitness HumaDutStqFastCombined HumaDutStqFastMixed.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge HumaDutStqStaOrigin HumaDutStqStaResult HumaDutStqProtocol HumaDutStqDataVersion HumaDutLoadHistory HumaDutLoadAddress.
From Huma Require Import HumaDutSqNextPins HumaDutSqNextControl HumaDutStqStaMux HumaDutStqUpdate HumaDutStqTrace.
From Huma Require Import HumaDutStqFastTypeQPendingCheck HumaDutStqFastTypeQPendingTools HumaDutStqFastTypeQPendingOne HumaDutSqNextWb HumaDutSqNextWbPins HumaDutStqStaTrMux HumaDutStqRead.
From Huma Require Import HumaDutReadTree.
From Huma Require Import HumaDutReadTree.
From Huma Require Import HumaDutStqFastTypeQAck HumaDutStqFastTypeQPulse HumaDutStqFastTypeQPeek HumaDutStqFastTypeQValid HumaDutStqFastTypeQVector HumaDutStqFastTypeQWbPort HumaDutStqFastTypeQPendingHistory HumaDutStqFastTypeQFall.
From Huma Require Import HumaDutStqFastTypeQBFClear HumaDutStqFastTypeQBFRead HumaDutStqFastTypeQBPayloadFault.
From Huma Require Import HumaDutStqFastTypeQBFRegister HumaDutStqFastTypeQNoA
 HumaDutWbRobGeneration HumaDutFrontRetired HumaDutNpcDeepStaTlbStable HumaDutStqStaMode
 HumaDutStqFastTypeQIdHistory HumaDutStqFastTypeQIdOr HumaDutStqFastTypeQIdentity
 HumaDutStqFastTypeQBTrace HumaDutStqFastTypeQRWindow HumaDutStqFastTypeQFront HumaDutStqFastTypeQExact.
From Huma Require Import HumaDutPipelineDirectMiss.
Module PipelineStqDirect.
Import StqFastTypeQAck StqFastTypeQPendingTools.
Import StqFastTypeQFall StqFastTypeQPulse StqFastTypeQValid StqFastTypeQSeen.
Import StqFastTypeQBPayloadFault.
Lemma witness init env s k n :
 DutTrace.legal init env s k -> (0<k)%nat -> (n<128)%nat ->
 StqFastTypeQBFRegister.memory (fst(s k)) n ->
 exists q,0<=q<64 /\ StqFastTypeQIdentity.stored (fst(s k)) q=Z.of_nat n /\
   open_entry (fst(s k)) q /\ fault (fst(s k)) q=true.
Proof.
 intros L K N (i&B&W&F).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (select _ _ H i n B N W) as A. exists (target (fst (s k)) i).
 split;[exact (proj2 (scheduled _ _ H _ B (proj1 A)))|].
 split;[unfold StqFastTypeQIdentity.stored;rewrite <- (StqFastTypeQPeek.tag _ _ _ _ _ L B);exact (proj2 A)|].
 split;[|exact F].
 destruct (StqFastTypeQWbPort.selected _ _ H i B (proj1 (scheduled _ _ H _ B (proj1 A)))) as [X Y].
 split;[exact X|]. destruct (SqWbd.wbd (fst (s k)) (target (fst (s k)) i)) eqn:D;[|reflexivity].
 pose proof (StqFastTypeQPendingHistory.exclusive _ _ _ _ _ L ltac:(lia)
    (proj2 (scheduled _ _ H _ B (proj1 A))) D) as U.
 unfold StqFastTypeQPendingTools.pending in U. rewrite Y in U. discriminate.
Qed.
Lemma generation init env s k q :
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> (0<k)%nat ->
 DutTrace.signal (env k) reset_n_id 1 1 -> 0<=q<64 -> MemReadyStore.live (fst(s k)) q=true ->
 exists u b, StqFastTypeQBTrace.generation env s k q u b.
Proof.
 intros L N K R Q X.
 destruct (NpcDeepTagUnited.shared _ _ _ _ L N (FrontRetired.pending _ _ _ _ L N)) as (D&C0&_).
 destruct (StqFastTypeQRProof.maintained _ _ _ _ L D N C0) as [G Windows].
 pose proof (StqFastTypeQRAll.conserved _ _ _ _ L D N G) as Ready.
 pose proof (StqFastTypeQRReady.derived _ _ _ _ L D N Ready) as Paid.
 assert (U:StqFastTypeQBTrace.trace env s k) by exact (conj (proj1 Ready) (conj Paid (conj D N))).
 destruct (StqFastTypeQBTrace.history _ _ _ _ _ 0 L U K R Q X ltac:(lia)) as (a&b&B&_).
 exists a,b. exact B.
Qed.

Lemma age init env s j n t m k q :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 (n<128)%nat -> WbRobGeneration.origin env s j n t m -> (S t<k<j)%nat ->
 0<=q<64 -> open_entry (fst(s k)) q -> StqFastTypeQIdentity.stored (fst(s k)) q=Z.of_nat n ->
 exists u b,(S t<=u)%nat /\ StqFastTypeQBTrace.generation env s k q u b.
Proof.
 intros L N B (C&I) K Q O Z.
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) as Lk.
 pose proof (proj1 (proj1 (proj2 C) k ltac:(lia))) as R.
 destruct (generation _ _ _ _ _ Lk ltac:(intros x y U;apply N;lia) ltac:(lia) R Q (proj1 O)) as (u&b&G).
 exists u,b. split;[|exact G].
 destruct (le_dec (S t) u) as [U|U];[exact U|]. exfalso.
 assert (S0:survives s (S t) k q).
 { intros h H. exact (proj2 (proj2 (proj2 (proj2 G) h ltac:(lia))) ltac:(lia)). }
 assert (Tag:StqFastTypeQIdentity.stored (fst(s(S t))) q=Z.of_nat n).
 { destruct (StqFastTypeQIdHistory.history init env s (S t) k q Lk ltac:(lia) Q)
     as [[_ V]|(h&p&A&Y&_)].
   - exact (eq_trans (eq_sym V) Z).
   - destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ h L ltac:(lia))) as [d H].
     pose proof (proj2 (StqFastTypeQExact.every _ _ H _ Q)
        (ex_intro _ p (conj Y (fun l V=>StqFastTypeQExact.unique _ _ _ _ Y V)))) as F.
     rewrite (S0 h A) in F. discriminate. }
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as Lt.
 destruct (Frame.at_edge _ _ _ _ Lt) as [d H].
 pose proof (proj1 (WbRobEnqueue.selected _ _ _ _ H B I)) as Repl.
 destruct (NpcDeepTagUnited.shared _ _ _ _ L N (FrontRetired.pending _ _ _ _ L N)) as (D&C0&_).
 pose proof (proj2 (StqFastTypeQRProof.maintained _ _ _ _ L D N C0) (S t) ltac:(lia)
    (proj1 (proj1 (proj2 C) (S t) ltac:(lia)))) as Window.
 refine (StqFastTypeQFront.separation _ _ _ _ _ Lt ltac:(lia) Repl
    (StqFastTypeQRWindow.residents _ Window) q Q _ Tag).
 split;[exact (proj1 (proj2 (proj2 (proj2 G) t ltac:(lia))))|].
 destruct (SqWbd.wbd (fst (s(S t))) q) eqn:W;[|reflexivity].
 pose proof (StqFastTypeQPendingHistory.sticky _ _ _ _ _ _ k q L C ltac:(lia) Q S0 W) as A.
 rewrite (proj2 O) in A. discriminate.
Qed.

Lemma clean init env s j k n t m :
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j -> (n<128)%nat ->
 WbRobGeneration.origin env s j n t m -> (S t<k<j)%nat ->
 (forall h q, (S t<=h<k)%nat -> 0<=q<64 -> miss (fst(s h)) q=false) ->
 ~StqFastTypeQBFRegister.memory (fst(s k)) n.
Proof.
 intros L N B O K Quiet M.
 destruct (witness _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) ltac:(lia) B M) as (q&Q&Z&A&F).
 destruct (age _ _ _ _ _ _ _ _ _ L (StqFastTypeQNoA.plain _ _ _ _ L N) B O K Q A Z) as (u&b&U&G).
 destruct G as (J&W&P).
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ u L ltac:(lia))) as [d H].
 assert (Alloc:SqNextControl.fresh (fst(s u)) q=true).
 { apply (proj2 (StqFastTypeQExact.every _ _ H _ Q)). exists b. split;[exact W|].
   intros l V. exact (StqFastTypeQExact.unique _ _ _ _ W V). }
 assert (Clear:forall h,(u<h<=k)%nat -> fault (fst(s h)) q=false).
 { intros h [D T]. induction D as [|h D IH].
   - rewrite (proj1 (StqFastTypeQBPayloadFault.step _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S u) L ltac:(lia)) Q)).
     unfold set. rewrite Alloc. reflexivity.
   - rewrite (proj1 (StqFastTypeQBPayloadFault.step _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S h) L ltac:(lia)) Q)).
     unfold set. rewrite (Quiet h q ltac:(lia) Q),(IH ltac:(lia)). destruct (SqNextControl.fresh (fst(s h)) q);reflexivity. }
 rewrite (Clear k ltac:(lia)) in F. discriminate.
Qed.

Theorem no_memory init env s j i t m k :
 DutTrace.legal init env s (S j) -> StqFastTypeQNoA.rv32im s j ->
 Priority.event (env j) (env(S j)) (fst(s j)) i -> CsrIrq.taken (fst(s j))=false ->
 let n:=RobPhysical.index (fst(s j)) i in WbRobGeneration.origin env s j n t m ->
 (S t<k<j)%nat -> StqStaMode.direct (fst(s j))=true ->
 ~StqFastTypeQBFRegister.memory (fst(s k)) n.
Proof.
 intros L N E _ n O K D.
 pose proof (DutEdge.previous _ _ _ _ L) as J.
 pose proof (proj1 (proj2 (proj2 (proj2 (RobPhysical.event _ _ _ _ _ L E))) i (le_n i))) as B.
 refine (clean _ _ _ _ _ _ _ _ J N B O K _).
 intros h q R Q. apply (PipelineDirectMiss.clear _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ h J ltac:(lia)) Q).
 rewrite (NpcDeepStaTlbStable.stable _ _ _ _ _ h _ J (proj1 O) ltac:(lia)). exact D.
Qed.

End PipelineStqDirect.
