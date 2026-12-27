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
Module PipelineDrobPf.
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
Definition choice t k c:=(S t<k<j)%nat /\ In c PtwDport.channels /\
 PtwDrobHistory.last_write s j (PtwDrob.robno old i) k (ReadZero.id (PtwDport.result c)).
Theorem written:exists t m k c,WbRobGeneration.origin env s j n t m /\ choice t k c.
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as NA.
 pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ P NA (FrontRetired.pending _ _ _ _ P NA))) as Dir.
 pose proof (RobHistory.event_source _ _ _ _ _ L E Dir i (Nat.le_refl i)) as Src.
 destruct (WbRobGeneration.source _ _ _ _ _ P Src) as (t&m&O).
 fold old n in O,Src.
 destruct (WbRobGeneration.held _ _ _ _ _ _ O) as (Time&B&_).
 pose proof (proj1 (RobPhysical.event _ _ _ _ _ L E)) as I.
 assert (Tag:PtwDrob.robno old i=Z.of_nat n).
 { unfold n,old in *. destruct j;[lia|].
   exact (eq_trans (GprOriginLink.row_id _ _ _ _ _ P I) (GprOriginCommit.occupied _ _ _ _ _ P B Src)). }
 assert (Live:forall k,(S t<k<j)%nat -> PtwDrobHistory.live (fst(s k)) (Z.of_nat n)).
 { intros k K. destruct (proj1 O) as [_ [R U]].
   exact (PipelineDrobLast.armed _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ k P ltac:(lia)) B
     (proj1 (R k ltac:(lia))) (U k ltac:(lia))). }
 destruct (PipelineDrobLast.history _ _ _ _ _ _ P B Live) as [Silent|(k&c&K&C&W)].
 - exfalso. refine (PipelineSyncPfRob.excluded _ _ _ _ P ltac:(lia) _ Pg).
   rewrite <- (PipelineTrapStepPulse.first _ _ _ _ L E Y).
   refine (PipelineSyncPfRob.window _ _ _ _ _ _ _ P NA O _ _).
   + intros k K b B0 _ A. destruct (PipelineLoadPfFlags.fault _ _) eqn:F;[|reflexivity].
     destruct (PipelineLoadBarePort.witness _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ k P ltac:(lia)) B0 A F)
       as (q&Q&U&X&H).
     rewrite (PipelineDrobLdAge.clear _ _ _ _ _ _ _ _ _ P NA O K Q U X ltac:(intros;apply Silent;lia)) in H.
     discriminate.
   + intros k K. exact (PipelineDrobStaAge.clean _ _ _ _ _ _ _ _ P N B O K ltac:(intros;apply Silent;lia)).
 - exists t,m,k,c. split;[exact O|]. unfold choice. rewrite Tag. exact (conj K (conj C W)).
Qed.
End Trace.
End PipelineDrobPf.
