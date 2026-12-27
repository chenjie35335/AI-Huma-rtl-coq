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
From Huma Require Import HumaDutPipelineSyncWriter HumaDutPipelineSyncBranch HumaDutPipelineSyncDrive HumaDutPipelineTrapDiag.
Module PipelineSyncSelected.
Import PipelineSyncDrive PipelineTrapDiagPorts StqFastTypeQOrigin.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let n:=RobPhysical.index old i.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis Y:CsrIrq.synchronous old=true.
Hypothesis Pg:PipelineTrapStepRecords.page s j.
Theorem last:exists t m k b,WbRobGeneration.origin env s j n t m /\ (S t<k<j)%nat /\ (6<=b<13)%nat /\
 fires (fst(s k)) n b /\ PipelineTrapDiag.written env s j=Some (value_at (fst(s k)) b) /\
 (forall r,(k<r<j)%nat -> drive (fst(s r)) n=None).
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as NA.
 pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ P NA (FrontRetired.pending _ _ _ _ P NA))) as Dir.
 destruct (WbRobGeneration.source _ _ _ _ _ P (RobHistory.event_source _ _ _ _ _ L E Dir i (Nat.le_refl i))) as (t&m&O).
 fold old n in O.
 destruct (WbRobGeneration.held _ _ _ _ _ _ O) as (T&B&_).
 assert (Pg0:~PipelineLoadPfFold.clean old n).
 { intro C. unfold n,i in C. rewrite (PipelineTrapStepPulse.first _ _ _ _ L E Y) in C.
   exact (PipelineSyncPfRob.excluded _ _ _ _ P ltac:(lia) C Pg). }
 assert (K:kind (fst(s(S t))) m=5 \/ kind (fst(s(S t))) m=6 \/ kind (fst(s(S t))) m=18).
 { destruct Pg as [G|G].
   - right;left. destruct (Z.eq_dec (kind (fst(s(S t))) m) 6) as [U|U];[exact U|].
     pose proof (PipelineSyncOpcode.faults _ _ _ _ _ _ _ false P NA O U) as F.
     unfold n,i in F. rewrite (PipelineTrapStepPulse.first _ _ _ _ L E Y) in F.
     exact (False_rect _ (PipelineSyncSideRob.excluded false _ _ _ _ P ltac:(lia) F G)).
   - destruct (Z.eq_dec (kind (fst(s(S t))) m) 5) as [U|U];[now left|].
     destruct (Z.eq_dec (kind (fst(s(S t))) m) 18) as [V|V];[now right;right|].
     pose proof (PipelineSyncOpcode.faults _ _ _ _ _ _ _ true P NA O ltac:(cbv iota;tauto)) as F.
     unfold n,i in F. rewrite (PipelineTrapStepPulse.first _ _ _ _ L E Y) in F.
     exact (False_rect _ (PipelineSyncSideRob.excluded true _ _ _ _ P ltac:(lia) F G)). }
 destruct (PipelineSyncWriter.exists_last _ _ _ _ _ _ _ P NA O Pg0) as ([|k]&y&Age&W&Silent&V);[lia|].
 destruct (selected _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S k) P ltac:(lia)) B
    (fun l=>PipelineSyncBranch.absent _ _ _ _ _ _ _ k l P NA O Age K) W) as (b&R&F&<-).
 exists t,m,(S k),b. exact (conj O (conj Age (conj R (conj F (conj V Silent))))).
Qed.
End Trace.
End PipelineSyncSelected.
