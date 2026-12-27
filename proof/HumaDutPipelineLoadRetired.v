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
From Huma Require Import HumaDutPipelineLoadPrfMux HumaDutPipelineLoadRsIndex
 HumaDutPipelineOperandGrant HumaDutPipelineRegisterVersion HumaDutPipelineLoadAgRoute
 HumaDutPipelineLoadChecker HumaDutFrontTranslation HumaDutPipelineLoadChosen HumaDutChecker.
From Huma Require Import HumaDutPipelineLoadOperand HumaDutPipelineLoadPaCertain
 HumaDutPipelineLoadAgReady HumaDutNpcDeepLdIqLsuFault.
From Huma Require Import HumaDutPipelineLoadBusyLaunch HumaDutNpcDeepStaTlbBusyEffective
 HumaDutPipelineStoreBoth HumaDutPipelineLoadAgDecode HumaDutCsrPathIqRs1 HumaDutPc.
From Huma Require Import HumaDutPipelineLoadReturned HumaDutPipelineLoadPf HumaDutPipelineDelivery
 HumaDutPipelineStoreWindow HumaDutStqStaMode HumaDutNpcDeepStaTlbStable.
From Huma Require Import HumaDutPipelineLoadWrite HumaDutCsrEvent.
From Huma Require Import HumaDutPipelineLoadWindow HumaDutPipelineLoadPfFinal.
Module PipelineLoadRetired.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.

Hypothesis M:StqStaMode.direct old=true.
Hypothesis Q:PipelineStoreWindow.quiet s j \/ bitSlice x 15 20=0.
Lemma supplied:PipelineLoadWindow.inputs env s j.
Proof.
 destruct (PipelineLoadPfFinal.complete _ _ _ _ L E N F I K) as (k&b&W).
 exact (PipelineLoadWindow.direct _ _ _ _ L N0 k b W M Q).
Qed.
Lemma supplied_all:PipelineLoadReport.safe env s j -> PipelineLoadWindow.inputs env s j.
Proof.
 intro S0. destruct (PipelineLoadPfFinal.complete _ _ _ _ L E N F I K) as (k&b&W).
 exact (PipelineLoadWindow.mapped _ _ _ _ L E N0 F I K k b W Q S0).
Qed.
Definition response:=bitSlice x 7 12<>0 -> PipelineLoadChosen.responses env s j.
Theorem priority : (PipelineLoadReport.safe env s j -> response) ->
 ((forall r,(17<=r<=25 \/ 62<=r<=70)%nat -> PhysicalEvent.passes st r) <->
 PipelineLoadReport.safe env s j).
Proof.
 intro R. exact (PipelineLoadWindow.priority _ _ _ _ L E N0 F I K supplied_all R).
Qed.
Corollary discard : bitSlice x 7 12=0 ->
 ((forall r,(17<=r<=25 \/ 62<=r<=70)%nat -> PhysicalEvent.passes st r) <->
 PipelineLoadReport.safe env s j).
Proof. intro Z. apply priority. intros _ NZ. contradiction. Qed.
Theorem reads : PipelineLoadReport.safe env s j ->
 forall r,(17<=r<=25 \/ 62<=r<=68)%nat -> PhysicalEvent.passes st r.
Proof.
 intros S0 r B. exact (PipelineLoadChecker.port _ _ _ _ L E N F I K r ltac:(lia) S0
  ltac:(lia) ltac:(lia) (fun _=>PipelineLoadWindow.origin _ _ _ _ L E N0 F I K S0 (supplied_all S0)) ltac:(lia)).
Qed.
Theorem checker : (PipelineLoadChecker.ready env s j -> response /\ FrontTranslation.memory env s j) ->
 (PhysicalChecker.checked st <-> PipelineLoadChecker.ready env s j).
Proof.
 intro R. apply (PipelineLoadChecker.checker _ _ _ _ L E N F I K).
 intros W. destruct (R W) as [C D]. destruct W as [S0 _].
 split;[exact (PipelineLoadWindow.origin _ _ _ _ L E N0 F I K S0 (supplied_all S0))|].
 split;[|exact D]. intros NZ.
 exact (proj2 (PipelineLoadChosen.data _ _ _ _ L E N F I K S0
   (PipelineLoadOperand.reduce _ _ _ _ L E N0 F I K
    (PipelineLoadReturned.reduce _ _ _ _ L N0
     (PipelineLoadWindow.discharge _ _ _ _ L E N0 F I K (supplied_all S0))))) (C NZ) NZ).
Qed.
End Report.
End PipelineLoadRetired.

