From Huma Require Import HumaDutCsrPathIqLoadResult HumaDutNpcDeepLdIqLsuClean HumaDutNpcDeepLdIqLsuBack.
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
From Huma Require Import HumaDutPipelineLoadRetired HumaDutPipelineLoadWord HumaDutExLoadAgFinal
 HumaDutExLoadAgUpdate HumaDutPipelineLoadPaVa HumaDutExLoadReplay.
From Huma Require Import HumaDutPipelineLoadMatch HumaDutPipelineLoadReply HumaDutPipelineLoadConsensus.
From Huma Require Import HumaDutPipelineLoadBus HumaDutPipelineLoadReplay HumaDutPipelineLoadIssued
 HumaDutNpcDeepLdKeep HumaDutNpcDeepLdWindow HumaDutNpcDeepLdIssue HumaDutNpcDeepLdDistinct
 HumaDutNpcDeepTagUnited HumaDutFrontRetired HumaDutCsrPathIqLoadPending HumaDutPipelineLoadEqual
 HumaDutPipelineLoadSaved HumaDutPipelineLoadDevicePort HumaDutPipelineLoadDevice HumaDutPipelineLoadForward
 HumaDutPipelineLoadWordMux HumaDutPipelineLoadRealign HumaDutPipelineLoadExtract HumaDutExLoadTree HumaDutExLoadMux HumaDutPc
 HumaDutNpcDeepLdIqLsuResult HumaDutNpcDeepLdIqLsuMux.
From Huma Require Import HumaDutPipelineLoadFormat HumaDutPipelineLoadWordPins HumaDutReadZero.
From Huma Require Import HumaDutPipelineLoadHazard HumaDutPipelineStoreResidency
 HumaDutPipelineLoadPhysicalData HumaDutPipelineStoreReport HumaDutStqProtocol.
From Huma Require Import HumaDutPipelineStoreChecker HumaDutPipelineSv32Load HumaDutPipelineFetchReport
 HumaDutPipelineWalk HumaDutPipelineDirect HumaDutPtwNextLineRecords HumaDutFaultData
 HumaDutKnownMismatch HumaDutCsrPathExact HumaDutPipelineLoadGuarded HumaDutPipelineLoadWordMux.
Module PipelineMemoryChecker.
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
Definition sources:=PipelineStoreWindow.quiet s j \/ bitSlice x 15 20=0.
Definition device k b :=
 PipelineLoadWordMux.device (fst(s k)) (ExLoadAgIssue.slot (fst(s k)) b)=true.
Definition device_word := LoadHistory.key x=8195 /\
 forall k b,ExLoadLast.final s j (ExLoadRetire.robno old i) k b -> device k b.
Definition supplied:=bitSlice x 7 12=0 \/ device_word \/ PipelineLoadPhysicalData.transfer env s j.
Lemma response:sources -> PipelineLoadReport.safe env s j -> supplied ->
 PipelineLoadRetired.response env s j.
Proof.
 intros Q S0 [Z|[[O D]|A]].
 - intro NZ. contradiction.
 - destruct (PipelineLoadPfFinal.complete _ _ _ _ L E N F I K) as (k&b&T).
   exact (PipelineLoadPhysicalData.device_word _ _ _ _ L E N0 F I K Q S0 k b T (D _ _ T) O).
 - exact (PipelineLoadPhysicalData.reduce _ _ _ _ L E N0 F I K Q S0 A).
Qed.
Theorem load : sources ->
 (PipelineLoadChecker.ready env s j -> supplied /\ FrontTranslation.memory env s j) ->
 (PhysicalChecker.checked st <-> PipelineLoadChecker.ready env s j).
Proof.
 intros Q D. apply (PipelineLoadRetired.checker _ _ _ _ L E N0 F I K Q).
 intro R. destruct (D R) as [A W]. exact (conj (response Q (proj1 R) A) W).
Qed.
Lemma direct_ready:PipelineDirect.direct old -> StqStaMode.direct old=true ->
 (PipelineLoadChecker.ready env s j <-> FaultData.aligned st /\ ~KnownMismatch.seip env s j i).
Proof.
 intros B D. unfold PipelineLoadChecker.ready,PipelineLoadReport.safe.
 fold i. rewrite (KnownMismatch.seip_iff env s j i). fold old st.
 unfold PipelineSv32Load.permit,PipelineFetchReport.accepts,PtwLineRecords.enabled.
 rewrite D. destruct B as [Z|Z].
 - unfold PipelineWalk.bare in Z. rewrite Z. cbn [andb]. tauto.
 - rewrite Z,andb_false_r. tauto.
Qed.
Theorem load_direct:PipelineDirect.direct old -> StqStaMode.direct old=true ->
 sources -> (FaultData.aligned st -> supplied) ->
 (PhysicalChecker.checked st <-> FaultData.aligned st /\ ~KnownMismatch.seip env s j i).
Proof.
 intros B D Q V. rewrite <- (direct_ready B D). apply (load Q).
 intro R. split;[exact (V (proj1 (proj1 (direct_ready B D) R)))|].
 destruct B as [Z|Z];[exact (PipelineWalk.bypass _ _ _ _ L E N Z)|].
 exact (PipelineWalk.machine _ _ _ _ L E N Z (fun _=>D)).
Qed.
Theorem load_walk:PipelineWalk.request env s j i x -> sources ->
 (PipelineLoadReport.safe env s j -> supplied) ->
 (PhysicalChecker.checked st <-> PipelineLoadChecker.ready env s j).
Proof.
 intros W Q D. apply (load Q). intro R.
 exact (conj (D (proj1 R)) (PipelineWalk.memory _ _ _ _ L E N W)).
Qed.
(* Each branch only asks for its own sources. In particular an immediate
   in the rs2 field of a load never creates a store-data obligation. *)
Definition operation:=
 (LoadHistory.loads (LoadHistory.key x)=true /\ sources /\ (FaultData.aligned st -> supplied)) \/
 (StqProtocol.stores (LoadHistory.key x)=true /\ PipelineStoreChecker.cases env s j).
End Report.
Section Both.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Theorem direct:PipelineDirect.direct old -> StqStaMode.direct old=true ->
 operation env s j ->
 (PhysicalChecker.checked st <-> FaultData.aligned st /\ ~KnownMismatch.seip env s j i).
Proof.
 intros B D [[K [Q U]]|[K C]].
 - exact (load_direct _ _ _ _ L E N0 F I K B D Q U).
 - exact (PipelineStoreChecker.direct _ _ _ _ L E N0 F I K B D C).
Qed.
Corollary bare:PipelineWalk.bare old -> operation env s j ->
 (PhysicalChecker.checked st <-> FaultData.aligned st /\ ~KnownMismatch.seip env s j i).
Proof. intro B. exact (direct (or_introl B) (PipelineDirect.data_bare s j B)). Qed.
Theorem translated:PipelineWalk.request env s j i x -> PipelineLoadHazard.clean env s j ->
 (LoadHistory.loads (LoadHistory.key x)=true \/ StqProtocol.stores (LoadHistory.key x)=true) ->
 (LoadHistory.loads (LoadHistory.key x)=true -> PipelineLoadChecker.ready env s j ->
   PipelineLoadGuarded.data env s j) ->
 (PhysicalChecker.checked st <->
  (if LoadHistory.loads (LoadHistory.key x) then PipelineLoadReport.safe env s j
   else PipelineStoreReport.safe env s j) /\ ~KnownMismatch.seip env s j i).
Proof.
 intros W C K D. rewrite <- (KnownMismatch.seip_iff env s j i).
 destruct (LoadHistory.loads (LoadHistory.key x)) eqn:A.
 - apply (PipelineLoadGuarded.checker _ _ _ _ L E N0 F I C A).
   intro R. exact (conj (D eq_refl R) (PipelineWalk.memory _ _ _ _ L E
     ltac:(intros t m T;apply N0;lia) W)).
 - destruct K as [Z|B];[discriminate|].
   exact (PipelineStoreChecker.walk _ _ _ _ L E N0 F I B W C).
Qed.
End Both.
End PipelineMemoryChecker.
