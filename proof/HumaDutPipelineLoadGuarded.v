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
Module PipelineLoadGuarded.
Import PipelineLoadHazard WbRobRetained.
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
Hypothesis C:clean env s j.
Lemma quiet:PipelineStoreWindow.quiet s j.
Proof.
 right. intros p n T.
 exact (safe _ _ _ _ p n (DutEdge.previous _ _ _ _ L)
  (StqFastTypeQNoA.plain _ _ _ _ (DutEdge.previous _ _ _ _ L) N) C ltac:(lia)).
Qed.
Theorem store:StqProtocol.stores (LoadHistory.key x)=true ->
 (PipelineStoreReport.ports s j /\ PipelineStoreReport.lanes env s j <-> PipelineStoreReport.safe env s j).
Proof.
 intro K. exact (PipelineStoreWindow.all_modes _ _ _ _ L E F I K N0 (or_introl quiet)).
Qed.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.
Lemma boundary k b:ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 PipelineLoadReport.safe env s j -> bitSlice x 7 12<>0 ->
 PipelineLoadFormat.boundary (fst(s k)) (ExLoadAgIssue.slot (fst(s k)) b).
Proof.
 intros T S0 NZ B.
 destruct (PipelineLoadIssued.available _ _ _ _ L E N0 F I K k b T S0 NZ) as (Q&V&X&_).
 destruct (PipelineLoadIssued.issued _ _ _ _ L E N0 F I K k b T S0 NZ) as [z M].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as A.
 assert (T0:(2<=k)%nat).
 { pose proof (proj1 (CsrPathIqLoadResult.selected _ _ _ _ _ _ _ _ P A (proj1 T) M)) as Pos.
   pose proof (proj1 (NpcDeepLdIqLsuClean.recover _ _ _ _ _ _ _ _ _ P A (proj1 T) M Q
     (proj1 (andb_prop _ _ V)) X)) as Ok.
   destruct (NpcDeepLdIqLsuBack.before _ _ _ _ _ (prefix _ _ _ _ k P (Nat.lt_le_incl _ _ (proj1 T)))
     ltac:(intros a b0 R;apply A;pose proof (proj1 T);lia) Pos Q V B Ok) as (t&W&_). lia. }
 exact (safe _ _ _ _ k _ P A C (conj T0 (proj1 T)) _ Q V X B).
Qed.
Definition data:=bitSlice x 7 12<>0 -> exists k b,
 ExLoadLast.final s j (ExLoadRetire.robno old i) k b /\
 PipelineLoadPhysicalData.matches env s j k (ExLoadAgIssue.slot (fst(s k)) b).
Lemma response:PipelineLoadReport.safe env s j -> data -> PipelineLoadRetired.response env s j.
Proof.
 intros S0 D. apply (PipelineLoadPhysicalData.reduce _ _ _ _ L E N0 F I K (or_introl quiet) S0).
 intro NZ. destruct (D NZ) as (k&b&T&W).
 exists k,b. exact (conj T (conj (boundary k b T S0 NZ) W)).
Qed.
Theorem priority:(PipelineLoadReport.safe env s j -> data) ->
 ((forall r,(17<=r<=25 \/ 62<=r<=70)%nat -> PhysicalEvent.passes st r) <->
 PipelineLoadReport.safe env s j).
Proof.
 intro D. exact (PipelineLoadRetired.priority _ _ _ _ L E N0 F I K (or_introl quiet)
   (fun S0=>response S0 (D S0))).
Qed.
Theorem checker:(PipelineLoadChecker.ready env s j -> data /\ FrontTranslation.memory env s j) ->
 (PhysicalChecker.checked st <-> PipelineLoadChecker.ready env s j).
Proof.
 intro D. apply (PipelineLoadRetired.checker _ _ _ _ L E N0 F I K (or_introl quiet)).
 intro R. destruct (D R) as [A W]. exact (conj (response (proj1 R) A) W).
Qed.
End Report.
End PipelineLoadGuarded.

