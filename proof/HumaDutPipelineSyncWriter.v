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
Module PipelineSyncWriter.
Import PipelineTrapDiagHistory PipelineTrapDiagPorts.
Lemma present d st n : observed d st -> (n<128)%nat ->
 drive st n=None -> PipelineSyncPfPorts.loads st n /\ ~StqFastTypeQBFRegister.memory st n.
Proof.
 intros H N X. split.
 - intros b I V A. exfalso. refine (PipelineTrapDiagLoad.fired _ _ _ H N _ X).
   exists (PipelineLoadPfPort.lane b). split;[|auto].
   assert (b=6%nat \/ b=7%nat \/ b=8%nat \/ b=9%nat) as [->|[->|[->| ->]]] by lia;cbn;auto.
 - intros (i&I&F&_). refine (PipelineTrapDiagStore.fired _ _ N _ X).
   unfold StqFastTypeQFall.memory. rewrite (StqFastTypeQPulse.equiv _ N).
   apply existsb_exists. exists (Stq.id (fst (StqFastTypeQPulse.gate i n))). split;[|exact F].
   apply in_map_iff. exists i. split;[reflexivity|apply in_seq;lia].
Qed.
Theorem exists_last init env s j n t m:
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 WbRobGeneration.origin env s j n t m -> ~PipelineLoadPfFold.clean (fst(s j)) n ->
 exists k y,(S t<k<j)%nat /\ drive (fst(s k)) n=Some y /\
  (forall r,(k<r<j)%nat -> drive (fst(s r)) n=None) /\ last s j n=Some y.
Proof.
 intros L N O Bad. destruct (WbRobGeneration.held _ _ _ _ _ _ O) as (T&B&_).
 assert (Aux:forall h,(S t<h<=j)%nat ->
    (forall k, (S t<k<h)%nat -> drive (fst(s k)) n=None) \/
    exists k y,(S t<k<h)%nat /\ drive (fst(s k)) n=Some y /\
       (forall r,(k<r<h)%nat -> drive (fst(s r)) n=None) /\ last s h n=Some y).
 { intros h [K Y]. induction K as [|k K IH];[left;intros;lia|].
   cbn [last]. destruct (proj1 O) as (_&R&U).
   unfold keep,SqNextUpdate.running. rewrite (WbRobCommit.running _ _ _ _ (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) (proj1 (R k ltac:(lia)))),(U k ltac:(lia)).
   cbn [negb andb]. destruct (drive (fst(s k)) n) as [z|] eqn:E.
   - right. exists k,z. repeat split;auto;intros;lia.
   - destruct (IH ltac:(lia)) as [D|(a&y&P&W&Q&X)].
     + left. intros b H. destruct (Nat.eq_dec b k) as [->|V];[exact E|apply D;lia].
     + right. exists a,y. split;[lia|]. split;[exact W|]. split;[|exact X].
       intros b H. destruct (Nat.eq_dec b k) as [->|V];[exact E|apply Q;lia]. }
 destruct (Aux j ltac:(lia)) as [D|R];[|exact R].
 exfalso. apply Bad. refine (PipelineSyncPfRob.window _ _ _ _ _ _ _ L N O _ _);intros k K;
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ k L ltac:(lia))) as [d H];
 destruct (present _ _ _ H B (D k K));assumption.
Qed.
End PipelineSyncWriter.
