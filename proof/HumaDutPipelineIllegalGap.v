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
Module PipelineIllegalGap.
Import Bus.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let tag:=word old 89888.
Let y:=PipelineTrapValue.payload old.
Definition gap:=tag=128 /\
 (if PipelineTrapDiag.delegated s j then
    if bitSlice x 0 2=?3 then y<>x else y<>bitSlice x 0 16
  else y<>0).
Definition tval:=
 if (tag=?16)||(tag=?32) then PipelineTrapDiag.written env s j=Some (PipelineDataEffective.address env s j)
 else if (tag=?2)||(tag=?64)||(tag=?128) then True else FtqPcRead.pc old=0.
Definition tail:=PipelineTrapRouting.valid s j /\ PipelineTrapRouting.vector s j mod 4=0 /\
 (tag<>2048 -> EpcStep.even old) /\ PipelineTrapReduced.cause env s j /\ tval /\ Seip.stable (env j) old.
Lemma original (T:tag=128) (P:y=x):gap <->
 if PipelineTrapDiag.delegated s j then bitSlice x 0 2<>3 /\ ~(0<=x<2^16) else x<>0.
Proof.
 unfold gap. rewrite P. destruct (PipelineTrapDiag.delegated s j);[|tauto].
 pose proof (PipelineTrapDiag.canonical x) as A. unfold PipelineTrapValue.illegal in A.
 destruct (Z.eqb_spec (bitSlice x 0 2) 3);tauto.
Qed.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis I:CsrIrq.taken old=false.
Hypothesis Y:CsrIrq.synchronous old=true.
Hypothesis Guard:DutTrace.guarded old (nth 113 assert_ports (0,0)).
Lemma illegal (T:tag=128):PipelineTrapDiag.illegal env s j <-> ~gap.
Proof.
 pose proof (PipelineTrapDiag.value_exact _ _ _ _ L E I Y Guard) as V.
 unfold PipelineTrapBefore.value,PipelineTrapDiag.tval in V. fold old i x tag in V. rewrite T in V.
 change (y=(if PipelineTrapDiag.delegated s j then PipelineTrapValue.illegal x else 0) <->
    PipelineTrapDiag.illegal env s j) in V.
 rewrite <-V. unfold gap,PipelineTrapValue.illegal.
 destruct (PipelineTrapDiag.delegated s j);[destruct (bitSlice x 0 2=?3)|];lia.
Qed.
Lemma split_value:PipelineTrapDiagMemory.tval env s j <-> ~gap /\ tval.
Proof.
 unfold PipelineTrapDiagMemory.tval,tval. fold old tag.
 destruct (Z.eqb_spec tag 128) as [T|T].
 - rewrite T. cbn [Z.eqb Pos.eqb orb]. rewrite (illegal T). tauto.
 - assert (D:~gap) by (intros [Q _];contradiction).
   rewrite orb_false_r. tauto.
Qed.
Theorem split_report:PipelineTrapDiagMemory.report env s j <-> ~gap /\ tail.
Proof.
 unfold PipelineTrapDiagMemory.report,tail. fold old tag. rewrite split_value. tauto.
Qed.
Lemma unchecked (Bad:gap):~PhysicalChecker.checked st.
Proof.
 intro C.
 pose proof (PipelineTrapPassive.necessary _ _ _ _ L E I Y Guard C) as Z.
 pose proof (proj1 (PipelineTrapDecision.reduce _ _ _ _ L E I Y Guard) Z) as D.
 pose proof (proj1 (proj2 (PipelineTrapCheck.classified _ _ _ _ L E I Y (proj1 Z)))) as Arb.
 assert (M:~PipelineIrqAdmits.missed old).
 { apply PipelineIrqAdmits.exact. exact (proj1 (IrqExact.presence_iff _ _ _ _ _ L E) (proj1 Arb)). }
 pose proof (proj1 (PipelineTrapBefore.decision _ _ _ _ L E N I M Y) D) as B.
 pose proof (proj1 (PipelineTrapDiag.exact _ _ _ _ L E I Y Guard) B) as A.
 pose proof (proj1 (PipelineTrapDiagMemory.equivalent _ _ _ _ L E N I) A) as R.
 exact (proj1 (proj1 split_report R) Bad).
Qed.
End Trace.
End PipelineIllegalGap.
