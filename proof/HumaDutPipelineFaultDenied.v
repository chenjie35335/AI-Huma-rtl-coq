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
From Huma Require Import HumaDutPipelineDrobTag HumaDutNpcDeepStaTlbLdGate HumaDutNpcDeepStaTlbCompete.
From Huma Require Import HumaDutPipelineSv32Load HumaDutPipelineSv32Store HumaDutPipelineDataPerm.
From Huma Require Import HumaDutPipelineFaultPort HumaDutPipelineSyncPacket HumaDutPipelineTrapDiag HumaDutPipelineDataEffective
 HumaDutPipelineDataRoot HumaDutPipelineSyncSideRob HumaDutPipelineSyncOpcode HumaDutPipelineDiagLoadWriter
 HumaDutPipelineDrobStaKind HumaDutStqFastTypeQOrigin HumaDutPipelineDataMatch HumaDutWalkNext.
From Huma Require Import HumaDutPipelineDiagStaWriter HumaDutPipelineSyncDrobTag.
From Huma Require Import HumaDutPipelineDataDenied HumaDutPipelineDataDeniedPulse
 HumaDutNpcDeepLdIqLsuStage HumaDutPipelineSv32Load HumaDutPipelineSv32Store.
From Huma Require Import HumaDutPipelineSyncDrobLoad HumaDutPipelineStaFault.
Module PipelineFaultDenied.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let n:=RobPhysical.index old i.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s (S j).
Let N0:StqFastTypeQNoA.rv32im s j:=fun t m T=>N t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis Y:CsrIrq.synchronous old=true.
Hypothesis D:StqStaMode.direct old=false.
Hypothesis Pg:PipelineTrapStepRecords.page s j.
Definition denied:=
 if Bus.word old 89888=?16 then PipelineSv32Store.permit old i=false else PipelineSv32Load.permit old i=false.
Lemma retire t m k u:
 WbRobGeneration.origin env s j n t m -> (S t<k<j)%nat -> (u<7)%nat ->
 PtwDrobHistory.origin s j i k (PipelineDataIndices.port u) ->
 Nat.leb 4 u=(Bus.word old 89888=?16) ->
 PipelineDataDeniedPulse.fault (fst(s k)) u -> denied.
Proof.
 intros O K U Z W F.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 refine (PipelineFaultPort.denied init env s j L t m k u O K Z D W _).
 refine (PipelineDataDenied.packet init env s k u (WbRobRetained.prefix _ _ _ _ k P ltac:(lia))
   ltac:(lia) U _ F).
 rewrite (NpcDeepStaTlbStable.stable _ _ _ _ _ k _ P (proj1 O) ltac:(lia)). exact D.
Qed.
Theorem both:denied.
Proof.
 destruct (PipelineFaultPort.origin _ _ _ _ L E N0 Y Pg) as (t&m&k&u&O&K&U&S0&Sil&Z).
 destruct S0 as [(l&I&->&V&R)|(l&I&->&V&R)].
 - refine (retire t m k _ O K U Z _
    (PipelineSyncDrobLoad.load init env s j k l n t m L E N0 Y Pg eq_refl O K I V R Sil)).
   unfold old. rewrite (PipelineSyncDrobTag.load init env s j k l n t m L E N0 Y Pg eq_refl O K I V R).
   change (Nat.leb 4 (l-14)=false). apply Nat.leb_gt. lia.
 - refine (retire t m k _ O K U Z _ _).
   + unfold old. rewrite (PipelineSyncDrobTag.store init env s j k l n t m L E N0 Y Pg eq_refl O K I V R).
     change (Nat.leb 4 (4+l)=true). apply Nat.leb_le. lia.
   + rewrite Nat.add_comm. exact (PipelineStaFault.store init env s j k l n t m L E N0 Y Pg eq_refl O K I V R).
Qed.
End Trace.
End PipelineFaultDenied.
