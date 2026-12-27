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
From Huma Require Import HumaDutPipelineTrapDiagLoad HumaDutPipelineTrapDiagHistory HumaDutPipelineTrapDiagPorts HumaDutPipelineTrapDiag HumaDutSqNextUpdate HumaDutPipelineTrapStepDemand HumaDutPipelineDataEffective.
From Huma Require Import HumaDutPipelineTrapRouting HumaDutSeip HumaDutEpcStep HumaDutFtqPcRead.
From Huma Require Import HumaDutStqFastTypeQFall HumaDutNpc HumaDutStqFastTypeQOwned HumaDutStqFastTypeQRAll HumaDutStqFastTypeQRProof HumaDutStqFastTypeQLaunch HumaDutStqFastTypeQRReady HumaDutPipelineTrapDiagStore HumaDutPipelineTrapDiagPage HumaDutPipelineTrapDecoder.
From Huma Require Import HumaDutPipelineTrapDiagMemory HumaDutPipelineTrapBefore HumaDutPipelineTrapValue HumaDutPipelineTrapCheck HumaDutPipelineTrapDecision HumaDutIrqExact HumaDutPipelineIrqAdmits HumaDutChecker.
From Huma Require Import HumaDutPipelineTrapPassive.
From Huma Require Import HumaDutPipelineIllegalCausePermit HumaDutPipelineTrapIllegal HumaDutPipelineFetchReport HumaDutPipelineAccess HumaDutPipelineSv32Load HumaDutPipelineSv32Store HumaDutLoadHistory.
Module PipelineIllegalCause.
Import Bus.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let tag:=word old 89888.
Definition gap:=tag=128 /\ PipelineIllegalCausePermit.valid old x.
Definition cause_tail:=
 if tag=?64 then PipelineFetchReport.accepts old i=false else PipelineFetchReport.accepts old i=true /\
 if tag=?16 then StqProtocol.stores (LoadHistory.key x)=true /\
   PipelineAccess.aligned env s j /\ PipelineSv32Store.permit old i=false
 else if tag=?32 then LoadHistory.loads (LoadHistory.key x)=true /\
   PipelineAccess.aligned env s j /\ PipelineSv32Load.permit old i=false
 else True.
Theorem split_cause:PipelineTrapReduced.cause env s j <-> ~gap /\ cause_tail.
Proof.
 unfold PipelineTrapReduced.cause,cause_tail,gap. fold old i x tag.
 destruct (Z.eqb_spec tag 128) as [T|T].
 - rewrite T. cbn [Z.eqb Pos.eqb]. rewrite PipelineIllegalCausePermit.rejected. tauto.
 - split;[intro A;split;[intros [B _];contradiction|exact A]|exact (@proj2 _ _)].
Qed.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis I:CsrIrq.taken old=false.
Hypothesis Y:CsrIrq.synchronous old=true.
Hypothesis Guard:DutTrace.guarded old (nth 113 assert_ports (0,0)).
Lemma unchecked (Bad:gap):~PhysicalChecker.checked st.
Proof.
 intro C.
 pose proof (PipelineTrapPassive.necessary _ _ _ _ L E I Y Guard C) as Z.
 pose proof (proj1 (PipelineTrapDecision.reduce _ _ _ _ L E I Y Guard) Z) as D.
 pose proof (proj1 (proj2 (PipelineTrapCheck.classified _ _ _ _ L E I Y (proj1 Z)))) as Arb.
 assert (M:~PipelineIrqAdmits.missed old).
 { apply PipelineIrqAdmits.exact. exact (proj1 (IrqExact.presence_iff _ _ _ _ _ L E) (proj1 Arb)). }
 pose proof (proj1 (PipelineTrapBefore.decision _ _ _ _ L E N I M Y) D) as B.
 destruct (proj1 (PipelineTrapReduced.exact _ _ _ _ L E I Y Guard) B) as (_&_&_&R&_).
 exact (proj1 (proj1 split_cause R) Bad).
Qed.
End Trace.
End PipelineIllegalCause.
