From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineLoadReport HumaDutStqFastTypeStore HumaDutIrqWinner.

From Huma Require Import HumaDutPipelineLoadPayload.
From Huma Require Import HumaDutStqDataVersion HumaDutAddMove.
From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadAgIssue HumaDutExLoadLast
 HumaDutExLoadRetire HumaDutPipelineLoadEffective HumaDutPipelineLoadPaHistory HumaDutWbRobRetained.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdOwnerRead.

From Huma Require Import HumaDutPipelineLoadPaRoute HumaDutPipelineLoadAgOwner
 HumaDutPipelineLoadAgSent HumaDutPipelineLoadAgLatch HumaDutPipelineLoadAgStay HumaDutCsrPathFlow
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutGprOriginLink HumaDutGprLastOp
 HumaDutStqFastTypeRetire HumaDutWbRobNonzero HumaDutGprPositive HumaDutWbRobOrdinary
 HumaDutOrdinaryEntry HumaDutStqWrite.
From Huma Require Import HumaDutLoadCore HumaDutGuard HumaDutPipelineLoadPfEdge HumaDutPipelineLoadPfFold HumaDutRobFlags HumaDutSqNextFields HumaDutRobDoneCursor HumaDutRobDonePort HumaDutSqNextEntries HumaDutWbRobRest HumaDutDest HumaDutExLoadTimeline HumaDutWbRobEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutNpcDeepLifeWait HumaDutFrontRetired HumaDutNpcDeepTagUnited HumaDutWbRobGeneration HumaDutWbRobLoadExpect HumaDutCsrPathCompletion HumaDutStqFastTypeReplay HumaDutStqFastTypeNormal HumaDutStqFastTypeEval HumaDutStqFastTypeLink HumaDutLdOwnerOrigin HumaDutWbRobEnqueue HumaDutMatchDispatch HumaDutCapture HumaDutRobDoneHistory HumaDutWbRobTransition.
From Huma Require Import HumaDutLdEnable.
From Huma Require Import HumaDutPipelineLoadPfDemand HumaDutPipelineLoadPfExclusive HumaDutPipelineLoadPfClear HumaDutPipelineLoadPfClaim HumaDutNpcDeepLdIqSc HumaDutNpcDeepPartSource HumaDutWbRobCommit.
From Huma Require Import HumaDutLdEnable.

From Huma Require Import HumaDutPipelineTrapStepPulse HumaDutPipelineTrapStepFault HumaDutPipelineTrapBackReduced
 HumaDutStqFastTypePf HumaDutRobFlags HumaDutDest HumaDutCsrPathCommit HumaDutStqProtocol HumaDutCsrIrq.
From Huma Require Import HumaDutPipelineSyncFetch HumaDutPipelineSyncPfRob HumaDutPipelineLoadBareFinal
 HumaDutPipelineStqDirect HumaDutPipelineTrapStepRecords HumaDutStqStaMode HumaDutPipelineWalk
 HumaDutPtwNextLineRecords HumaDutPipelineDirect.
From Huma Require Import HumaDutPipelineDrobLast HumaDutPipelineDrobStaAge HumaDutPipelineDrobLdAge HumaDutPipelineLoadBarePort
 HumaDutPipelineLoadPfFlags HumaDutPtwNextDrob HumaDutPtwNextDport HumaDutPtwNextDrobHistory HumaDutPtwNextDrobRead
 HumaDutGprOriginCommit HumaDutGprOriginLink HumaDutWbRobRetained HumaDutReadZero HumaDutWalkNext.
From Huma Require Import HumaDutPipelineSyncSideRob HumaDutPipelineSyncSideFold HumaDutNpcDeepLoadTlbClass HumaDutNpcDeepLdWindow HumaDutStqFastTypeQIssue HumaDutStqFastTypeQOrigin HumaDutStqFastTypeAmoCause HumaDutStqFastTypeQOpClass HumaDutStqFastTypeQRProof HumaDutStqFastTypeQRing HumaDutStqFastTypeQREdge HumaDutStqFastTypeQIdentity HumaDutStqFastTypeQRWindow HumaDutStqFastTypeQBPayload HumaDutMatchDecodeBus HumaDutRobDoneEnqueue.
From Huma Require Import HumaDutPipelineSyncLr.
From Huma Require Import HumaDutPipelineSyncOpcode HumaDutPipelineTrapDiagHistory HumaDutPipelineTrapDiagPorts HumaDutPipelineTrapDiagLoad HumaDutPipelineTrapDiagStore HumaDutStqFastTypeQFall HumaDutStqFastTypeQPulse HumaDutStqFastTypeQBFRegister HumaDutPipelineLoadPfPort HumaDutWbRobLoadFire HumaDutWbRobLanes HumaDutStq HumaDutSqNextUpdate.
From Huma Require Import HumaDutPipelineSyncPfPorts.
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
 HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace
 HumaDutReadRoute.
From Huma Require Import HumaDutSqCursor HumaDutStqUpdate HumaDutSqNextCert HumaDutStqDataForward HumaDutArbMarks HumaDutStqDataPath HumaDutRobDoneTally.
Import Stq StqWrite.
From Huma Require Import HumaDutStqFastTypeQOrigin HumaDutNpcNextGates HumaDutNpcNextExpect
 HumaDutNpcNextCarry HumaDutNpcNextTable HumaDutNpcNextPort HumaDutWbRobCommit HumaDutSqNextWb
 HumaDutSqNextFields HumaDutSqNextEntries HumaDutRobDoneProgress.
From Huma Require Import HumaDutStqFastTypeQFall HumaDutStqFastTypeQSeen HumaDutStqCommit HumaDutNpc
 HumaDutLdEnable HumaDutSqNextGeneration.
From Huma Require Import HumaDutStqFastTypeQOwned.
From Huma Require Import HumaDutLdOwnerClass HumaDutRobDoneOffers.

From Huma Require Import HumaDutMemReadyStore HumaDutMemReadyRing.


From Huma Require Import HumaDutStqArray.



From Huma Require Import HumaDutRobDoneDispatch.
From Huma Require Import HumaDutRobDoneSend.

From Huma Require HumaStoreChecker.

From Huma Require Import HumaDutSqNextWbPins HumaDutStqArray HumaDutStqRead HumaDutSqWbd HumaDutReadTree.



From Huma Require Import HumaDutRobDoneRecovery HumaDutRobDoneCapacity.
From Huma Require Import HumaDutNpcNextPacket HumaDutNpcDeepLaunch HumaDutNpcDeepRelay
 HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextDispatch.
From Huma Require Import HumaDutNpcDeepJointAll HumaDutStqFastTypeQBranch.
Module PipelineSyncBranch.
Lemma absent start env s j n h m t l:
 DutTrace.legal start env s j -> StqFastTypeQPlain.no_atomic s j ->
 WbRobGeneration.origin env s j n h m -> (S h<S t<j)%nat ->
 StqFastTypeQOrigin.kind (fst(s(S h))) m=5 \/ StqFastTypeQOrigin.kind (fst(s(S h))) m=6 \/ StqFastTypeQOrigin.kind (fst(s(S h))) m=18 ->
 NpcNextPort.hit (fst(s(S t))) l (Z.of_nat n)=false.
Proof.
 intros L NA Origin T K. destruct (WbRobGeneration.held _ _ _ _ _ _ Origin) as (_&N&_).
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as Lt.
 pose proof (DutEdge.previous _ _ _ _ Lt) as P.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S h) L ltac:(lia))) as [e H0].
 pose proof (proj1 (WbRobEnqueue.selected _ _ _ _ H0 N (proj2 Origin))) as F.
 assert (Nt:StqFastTypeQPlain.no_atomic s t) by (intros u b A;apply NA;lia).
 destruct (NpcDeepTagUnited.shared _ _ _ _ P Nt (FrontRetired.pending _ _ _ _ P Nt)) as (Dx&A&_&_).
 pose proof (NpcDeepTagUnited.shared _ _ _ _ Lt ltac:(intros u b Z;apply NA;lia)
   (FrontRetired.pending _ _ _ _ Lt ltac:(intros u b Z;apply NA;lia))) as [_ [_ [_ Repair]]].
 pose proof (NpcDeepJointAll.current _ _ _ _ Lt Dx Nt A (fun y V=>Repair y ltac:(lia))
    (proj1 (proj1 (proj2 (proj1 Origin)) t ltac:(lia)))) as R.
 destruct (NpcNextPort.hit (fst (s (S t))) l (Z.of_nat n)) eqn:E;[|reflexivity]. exfalso.
 unfold NpcNextPort.hit in E. apply andb_true_iff in E as [I D]. apply Z.eqb_eq in D.
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as O.
 destruct (NpcDeepRelay.issue _ _ _ _ _ O I) as [B (_&_&_&_&_&_&_&_&X)].
 specialize (R l (proj2 (NpcDeepLaunch.recent _ _ _ _ _ O I)) B).
 rewrite <-X,D,Nat2Z.id in R. destruct R as [U V].
 destruct (Nat.eq_dec (S h) t) as [W|W].
 - destruct t as [|t];[lia|]. pose proof (DutEdge.previous _ _ _ _ O) as G.
   destruct (RobCapacity.on_trace _ _ _ _ G) as [C M]. destruct (Frame.at_edge _ _ _ _ G) as [d H].
   apply (RobSurvivor.member _ _ N) in U as [x [Q Z0]].
   replace (S h) with (S t) in F by lia.
   rewrite (RobRetention.replaced _ _ N),(RobAllocation.occupied _ _ H _ _ C M N Q Z0) in F. discriminate.
 - pose proof (PipelineSyncOpcode.row _ _ _ _ _ _ _ L Origin t ltac:(lia)) as Y.
   unfold StqFastTypeQRing.row in Y. destruct V as [V|[V|V]];rewrite V in Y;cbn in Y;lia.
Qed.
End PipelineSyncBranch.
