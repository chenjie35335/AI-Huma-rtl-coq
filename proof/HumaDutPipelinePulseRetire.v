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
From Huma Require Import HumaDutPipelinePulseCheck HumaDutStqFastTypeQBPayload
 HumaDutStqFastTypeQBPayloadAge HumaDutPipelineStoreReport HumaDutStqProtocol.
Module PipelinePulseRetire.
Import PipelinePulseCheck StqFastTypeQBPayload StqFastTypeQBPayloadAge.
Lemma checked env s t v k: check s t v k=true ->
 PipelineStoreBoth.pending env s t v k.
Proof.
 intros C p n u B P A. right. exact (proj1 (exact_check _ _ _ _) C p n u B P A).
Qed.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let base:=snd (AddMove.version old j i x).
Let payload:=snd (StqDataVersion.rs2 old j i x).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Definition store_checks:=
 forall a b,span env s j i a b ->
 (0<base<128 -> forall k l,last (sta env s j i) a j k l -> check s (Nat.pred a) base k=true) /\
 (payload<>0 -> forall k l,last (std s j i) a j k l -> check s (Nat.pred a) payload k=true).
Theorem store:StqProtocol.stores (LoadHistory.key x)=true ->
 (PipelineStoreReport.safe env s j -> store_checks) ->
 (PipelineStoreReport.ports s j /\ PipelineStoreReport.lanes env s j <-> PipelineStoreReport.safe env s j).
Proof.
 intros K C. apply (PipelineStoreBoth.priority _ _ _ _ L E F I K N0).
 - intros S0 a b B k l M _ _ _ _ _ _ _ v V. apply checked.
   exact (proj1 (C S0 a b B) V k l M).
 - intros S0 _ NZ t b B k l M. apply checked.
   exact (proj2 (C S0 (S t) b B) NZ k l M).
Qed.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.
Definition load_checks:=
 forall k b,ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 forall h a,ExLoadAgHistory.paired s k q (S h) a ->
 base<>0 -> check s h base (Nat.pred a)=true.
Lemma supplied:StqStaMode.direct old=true -> load_checks -> PipelineLoadWindow.inputs env s j.
Proof.
 intros D C. destruct (PipelineLoadPfFinal.complete _ _ _ _ L E N F I K) as (k&b&W).
 exists k,b. split;[exact W|]. split;[|fold old;congruence].
 intros h m a l Pa _ _ V. apply checked. exact (C k b W h a Pa V).
Qed.
Lemma supplied_all:PipelineLoadReport.safe env s j -> load_checks -> PipelineLoadWindow.inputs env s j.
Proof.
 intros S0 C. destruct (PipelineLoadPfFinal.complete _ _ _ _ L E N F I K) as (k&b&W).
 refine (PipelineLoadWindow.mapped_pending _ _ _ _ L E N0 F I K k b W _ S0).
 intros h m a l Pa _ _ V. apply checked. exact (C k b W h a Pa V).
Qed.
Theorem load:
 (PipelineLoadReport.safe env s j -> load_checks) ->
 (PipelineLoadReport.safe env s j -> bitSlice x 7 12<>0 -> PipelineLoadChosen.responses env s j) ->
 ((forall r,(17<=r<=25 \/ 62<=r<=70)%nat -> PhysicalEvent.passes st r) <->
 PipelineLoadReport.safe env s j).
Proof.
 intro C. exact (PipelineLoadWindow.priority _ _ _ _ L E N0 F I K (fun S0=>supplied_all S0 (C S0))).
Qed.
End Report.
End PipelinePulseRetire.

