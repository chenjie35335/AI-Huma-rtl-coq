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
Module PipelineFaultIndices.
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
Theorem both:
 PipelineTrapDiag.written env s j=Some (PipelineDataEffective.address env s j) ->
 PipelineDataRoot.indices env s j.
Proof.
 intro A.
 destruct (PipelineFaultPort.origin _ _ _ _ L E N0 Y Pg) as (t&m&k&u&O&K&U&S0&_&Z).
 refine (PipelineDataIndices.indices init env s j L k u ltac:(lia) U Z _ (PipelineSyncPacket.nonzero _ _ _ _ L E N Y D Pg)).
 destruct S0 as [(l&I&->&V&R)|(l&I&->&V&R)].
 - pose proof (PipelineSyncDrobTag.load init env s j k l n t m L E N0 Y Pg eq_refl O K I V R) as Page.
   destruct (PipelineDiagLoadWriter.vpn init env s j n t m k l L E N0 Y Page eq_refl O K I V R) as (y&W&B).
   rewrite A in W. injection W as W. subst y. symmetry. exact B.
 - pose proof (PipelineSyncDrobTag.store init env s j k l n t m L E N0 Y Pg eq_refl O K I V R) as Page.
   destruct (PipelineDiagStaWriter.vpn init env s j n t m k l L E N0 Y Page eq_refl O K I V R) as (y&W&B).
   rewrite A in W. injection W as W. subst y. symmetry. exact B.
Qed.
End Trace.
End PipelineFaultIndices.
