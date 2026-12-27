From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From Huma Require Import HumaDutPriority HumaDutEdge HumaDutGprOrigin HumaDutLdEnable
 HumaDutStqFastTypeQNoA HumaDutRobDonePhysical.
From coqutil.Z Require Import BitOps.

#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutWbRobNonzero HumaDutWbRobTransition HumaDutPrf.
From Huma Require Import HumaDutPipelineDelivery HumaDutPipelineJoint HumaDutGprLastPath
 HumaDutRobDonePort.
From Huma Require Import HumaDutGprLastOp HumaDutGprIqFire HumaDutWbRobOrdinary
 HumaDutNpcDeepLdIqReturn HumaDutGprOriginMatch.
From Huma Require Import HumaDutGprOrigin HumaDutExAlu HumaDutLdEnable.
From Huma Require Import HumaDutPipelinePending.

From Huma Require Import HumaDutGprLastTrace.

From Huma Require Import HumaDutNpcDeepLdIqStall.

From Huma Require Import HumaDutPipelineLastHit HumaDutPipelineLsu.
From Huma Require Import HumaDutGprLast HumaDutWbRobRetained HumaDutArbResults HumaDutReadZero HumaDutArbIssue
 HumaDutArbExec HumaDutArbInteger HumaDutWbRobExclusive HumaDutGprLastAlu HumaDutBus HumaDutArbReplay HumaDutCsrIrq
 HumaDutPipelineProductStall HumaDutPipelineProductRead HumaDutExMulLookup HumaDutExAluGpr.
From Huma Require HumaMul.
From Huma Require Import HumaDutPipelineProductReplay HumaDutPipelineDivideStall HumaDutPipelineDivideClass HumaDutPipelineDivideDrive HumaDutExDiv.
From Huma Require Import HumaDutPipelineResult.
Module PipelineDivideReplay.
Import PipelineProductReplay WbRobNonzero WbRobTransition.
Theorem run init env s k i :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env (S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 LdEnable.trap (fst(s k))=false ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 PipelineDivideClass.encoding x -> bitSlice x 7 12<>0 ->
 Prf.preg (fst(s k)) i<>0 -> PipelineProductRead.received PipelineProductStall.prior s k i ->
 data s k i (ExDiv.DC.expected (PipelineDivideDrive.model (bitSlice x 12 15) (Bus.word (fst(s(S k))) 215200) (Bus.word (fst(s(S k))) 215215))).
Proof.
 intros L E R T x O NZ Tag Sup.
 refine (PipelineResult.run init env s k i (fun st z=>Bus.word st z=
    ExDiv.DC.expected (PipelineDivideDrive.model (bitSlice x 12 15)
       (Bus.word (fst(s(S k))) 215200) (Bus.word (fst(s(S k))) 215215))) L E R Tag
    (fun t m A=>GprLastOp.ordinary _ _ _ _ _ _ _ L E A (proj1 O)) _).
 intros t m A p P C.
 exact (PipelineDivideStall.produced _ _ _ _ _ _ _ _ L E R T O NZ A P (Sup t m A p P C)).
Qed.
End PipelineDivideReplay.
