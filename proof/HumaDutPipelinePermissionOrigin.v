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
From Huma Require Import HumaDutPipelineDrobPf HumaDutPipelineDrobLoadFlag HumaDutPipelineDrobStaFlag
 HumaDutPipelineDrobFlag HumaDutPipelineRobGeneration HumaDutNpcDeepStaTlbPins HumaDutNpcDeepStaTlbRoute
 HumaDutNpcDeepStaTlbLdArray HumaDutNpcDeepStaTlbOwner HumaDutPipelineClosure.
From Huma Require Import HumaDutPipelineDrobAge HumaDutPipelineDrobEdge HumaDutPipelinePermissionRead
 HumaDutPipelinePermissionRetire HumaDutPipelineDataPermAll HumaDutPipelineDataBypassConsumed
 HumaDutPipelineDataIndices HumaDutNpcDeepStaTlbLast HumaDutNpcDeepStaTlbStable
 HumaDutNpcDeepStaTlbMode HumaDutPipelineDataGap HumaDutPtwNextAccess HumaDutStqWrite HumaDutReclaim
 HumaDutPipelineStoreWalkLast HumaDutPipelineDataPermLoad.
Module PipelinePermissionOrigin.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let n:=RobPhysical.index old i.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Lemma access t m k u wr :
 WbRobGeneration.origin env s j n t m ->
 (S t<k<j)%nat -> (u<7)%nat -> Nat.leb 4 u=wr ->
 StqStaMode.direct old=false ->
 PipelineDataBypassConsumed.valid (fst(s k)) u ->
 NpcDeepStaTlbLast.last s j (PtwDrob.robno old i) k (PipelineDataIndices.port u) ->
 PipelineDataGap.permit env s j wr.
Proof.
 intros O K U W D V [X R].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as NA.
 pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ P NA (FrontRetired.pending _ _ _ _ P NA))) as Dir.
 pose proof (RobHistory.event_source _ _ _ _ _ L E Dir i (Nat.le_refl i)) as Src.
 destruct (WbRobGeneration.held _ _ _ _ _ _ O) as (Time&B&_).
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 assert (Tag:PtwDrob.robno old i=Z.of_nat n).
 { unfold n,old in *. destruct j;[lia|].
   exact (eq_trans (GprOriginLink.row_id _ _ _ _ _ P I) (GprOriginCommit.occupied _ _ _ _ _ P B Src)). }
 assert (Live:forall v,(S t<v<j)%nat -> PtwDrobHistory.live (fst(s v)) (PtwDrob.robno old i)).
 { rewrite Tag. intros v A. destruct (proj1 O) as [_ [F G]].
   exact (PipelineDrobLast.armed _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ v P ltac:(lia)) B
     (proj1 (F v ltac:(lia))) (G v ltac:(lia))). }
 assert (Last:PtwDrobHistory.last_write s j (PtwDrob.robno old i) k (PipelineDataIndices.port u)).
 { split;[lia|]. split;[exact (Live k K)|]. split;[exact X|].
   intros v A. split;[apply Live;lia|exact (R v A)]. }
 assert (C:In (PipelineDataBypassConsumed.chan u) PtwDport.channels).
 { apply nth_In. exact U. }
 pose proof (PipelineDrobAge.generation _ _ _ _ L E N t m k _ O (conj K (conj C Last))) as F.
 pose proof (PipelineDrobEdge.held _ _ _ _ _ _ _ P
    (proj1 (PtwDrob.on_trace _ _ _ _ _ P I)) Last) as H.
 refine (proj1 (PipelinePermissionRetire.retire init env s j (S t) n k u wr P (proj1 O) ltac:(lia) I _ W) _).
 - split;[exact (PipelinePermissionRead.all_slots _ _ _ _ _ P I (eq_trans H F))|exact Last].
 - refine (PipelineDataPermAll.packet _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ k P ltac:(lia)) ltac:(lia) U _ V).
   unfold old in D.
   rewrite <- (NpcDeepStaTlbStable.stable _ _ _ _ _ k _ P (proj1 O) ltac:(lia)) in D.
   unfold StqStaMode.direct,StqWrite.grab,StqWrite.cut in D.
   rewrite PipelinePermissionRetire.mode,Reclaim.extract in D by lia. exact D.
Qed.
End Trace.
End PipelinePermissionOrigin.
