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
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutCsrEvent.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutFrontRetired HumaDutFrontTranslation HumaDutGprOrigin
 HumaDutGprOriginMatch HumaDutStqFastTypeQNoA HumaDutIrqWinner.

From Huma Require Import HumaDutNormalBank HumaDutPipelineLoadReport HumaDutCsrPathExact.
From Huma Require Import HumaDutChecker HumaDutNpcDeepLdFlush.
From Huma Require Import HumaDutPipelineStoreReport HumaDutPipelineStorePorts
 HumaDutPipelineStoreWindow HumaDutPipelineSv32Store HumaDutPipelineFetchReport
 HumaDutStqProtocol HumaDutStqFastTypeStore HumaDutPipelineWidth HumaDutOrdinaryEntry
 HumaDutFrame HumaDutLoadCore HumaDutNpcFetch HumaDutEdgeRetire HumaDutLoadDecode HumaDutSequential
 HumaDutPipelinePassive HumaDutPipelineWalk HumaDutPipelineLoadHazard HumaDutPipelineLoadGuarded.
From Huma Require Import HumaDutPipelineStoreFault HumaDutPipelineDirect HumaDutFaultData
 HumaDutKnownMismatch HumaDutStqStaMode HumaDutPipelineStoreResidency.
From Huma Require Import HumaDutPipelineDualIssue HumaDutPipelineDualInteger
 HumaDutGprPositiveLookup HumaDutPipelineArithmetic HumaDutArithmetic
 HumaDutPipelinePageReport HumaDutPipelineIntegerReport HumaDutPipelineRetry.
From Huma Require Import HumaDutPipelineDualChecker HumaDutPipelineDualWitness
 HumaDutPipelineGprReverse HumaDutGprData HumaDutPipelineWalkContract
 HumaDutPipelineZicsrWalk HumaDutWalkNextMode HumaDutCsrIrq HumaDutLdEnable
 HumaDutPipelineStable HumaDutPipelineRetirement.
From Huma Require Import HumaDutGprCommit HumaDutGprPositive HumaDutGprPositiveAddress
 HumaDutStqFastTypeRetire HumaDutResultRd HumaDutUValue HumaDutExLoadReplay
 HumaDutCapture HumaDutCapture0 HumaDutPc HumaDutSlotsBank0.
Import Capture PhysicalPc.
From Huma Require Import HumaDutPipelineOperandReference HumaDutPipelineRegisterReference
 HumaDutPipelineIntegerReport HumaDutPipelineDivide HumaDutPipelineDivideDrive HumaDutExDiv HumaDutExDivGpr
 HumaDutExAlu HumaDutExMulLookup HumaMul HumaDutCompareReg HumaDutExCompare
 HumaDutShiftRef HumaDutShiftLookup HumaDutShiftProducer HumaDutAddImmediate HumaDutAddProducer
 HumaDutLogicProducer HumaDutCompareImm HumaDutNpcNextIndirect HumaDutNpcNextStep
 HumaDutSeqCompare HumaDutSeqFetch HumaDutRdLookup HumaDutReadZero HumaDutLoadDecode HumaDutPipelineStoreMasks
 HumaDutStqDataVersion HumaDutPipelineIntegerWalk HumaDutPipelineWidth HumaDutLoadFetch.
From Huma Require Import HumaDutPipelineIntegerBefore HumaDutPipelineIntegerDelta.
Module PipelineRecentCalc.
(* Computation is used only at encodings covered by eval. *)
Definition calc x a b :=
 let f:=bitSlice x 12 15 in let g:=bitSlice x 25 32 in
 let imm:=x mod 128=?19 in
 let y:=if imm then NpcNextIndirect.immediate x else b in
 let n:=if imm then bitSlice x 20 25 else bitSlice b 0 5 in
 if negb imm && (g=?1) then
  if f=?0 then HumaMul.expected HumaMul.MUL a b else
  if f=?1 then HumaMul.expected HumaMul.MULH a b else
  if f=?2 then HumaMul.expected HumaMul.MULHSU a b else
  if f=?3 then HumaMul.expected HumaMul.MULHU a b else
  ExDiv.DC.expected (PipelineDivideDrive.model f a b)
 else if f=?0 then ExAlu.result (if negb imm && (g=?32) then ExAlu.SUB else ExAlu.ADD) a y
 else if f=?1 then ShiftRef.result ShiftRef.SLL a n
 else if f=?2 then ExCompare.answer true a y
 else if f=?3 then ExCompare.answer false a y
 else if f=?4 then ExAlu.result ExAlu.XOR a y
 else if f=?5 then ShiftRef.result (if g=?32 then ShiftRef.SRA else ShiftRef.SRL) a n
 else if f=?6 then ExAlu.result ExAlu.OR a y
 else ExAlu.result ExAlu.AND a y.
Lemma eval x a b y:PipelineIntegerBefore.eval x a b y -> calc x a b=y.
Proof.
 intro V. destruct V;unfold calc;cbv zeta.
 - destruct H as (O&F&G). rewrite O,F,G. destruct c;reflexivity.
 - destruct H as (O&F&G). rewrite O,F,G. destruct c;reflexivity.
 - destruct H as (O&F&G). rewrite O,F,G. destruct c;reflexivity.
 - destruct H as (O&F&G). rewrite O,F,G. destruct c;reflexivity.
 - destruct H as (O&G&F). rewrite O,G.
   set (f:=bitSlice x 12 15) in *.
   rewrite (proj2 (Z.eqb_neq f 0) ltac:(lia)),(proj2 (Z.eqb_neq f 1) ltac:(lia)),
     (proj2 (Z.eqb_neq f 2) ltac:(lia)),(proj2 (Z.eqb_neq f 3) ltac:(lia)). reflexivity.
 - destruct H as (O&F). rewrite O,F. reflexivity.
 - destruct H as (O&F&G). rewrite O,F. destruct c;try discriminate;reflexivity.
 - destruct H as (O&F). rewrite O,F. destruct c;reflexivity.
 - destruct H as (O&F&G). rewrite O,F,G. destruct c;reflexivity.
Qed.
Lemma immediate x a b v:x mod 128=19 -> calc x a b=calc x a v.
Proof. intro O. unfold calc. rewrite O. reflexivity. Qed.
Lemma same x a b u v:calc x a b=calc x u v -> PipelineIntegerDelta.unchanged x a b u v.
Proof.
 intros D. apply PipelineIntegerDelta.all. intros r t R T.
 rewrite <- (eval _ _ _ _ R),<- (eval _ _ _ _ T). exact D.
Qed.
End PipelineRecentCalc.
