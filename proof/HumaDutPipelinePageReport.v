From Coq Require Import ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutSlots HumaDutPriority HumaDutEdge HumaDutPipelineWidth
 HumaDutPipelineStore HumaDutPipelineIntegerReport HumaDutStqFastTypeQNoA HumaDutOrdinaryEntry
 HumaDutStqProtocol HumaDutLoadHistory HumaDutGprOrigin HumaDutGprOriginMatch HumaDutFrontRetired
 HumaDutFrontTranslation HumaDutCsrEvent HumaDutChecker.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutGprPositiveLookup.

From Huma Require Import HumaDutBus HumaDutFaultPage HumaDutFaultStore HumaDutPipelineWalk
 HumaDutPipelineNormal HumaDutKnownMismatch HumaDutIrqWinner.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutPipelineDirect.
From Huma Require Import HumaDutPipelineStoreFault.
From Coq Require Import List.
From Huma Require Import HumaDutRefinement HumaDutFetchValid.
Import ListNotations Bus.
Module PipelinePageReport.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis W:PipelineWalk.request env s j i x.
Lemma translation : Refinement.translation env s j i.
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ P N)) as R.
 exact (proj2 (FrontTranslation.reduce _ _ _ _ L
  (or_intror (conj (or_intror R) (PipelineWalk.memory _ _ _ _ L E N W))))).
Qed.
Lemma necessary : PhysicalChecker.checked st -> PhysicalEvent.passes st 25.
Proof.
 unfold PhysicalChecker.checked. intros A. apply Forall_concat in A.
 exact (proj1 (Forall_nth _ _) A 25%nat [] ltac:(vm_compute;lia)).
Qed.
Theorem normal : PipelineNormal.request env s j i x ->
 (PhysicalChecker.checked st <-> PhysicalEvent.passes st 25 /\ ~KnownMismatch.seip env s j i).
Proof.
 intros U. assert (Y: PhysicalEvent.passes st 25 ->
   (PhysicalChecker.checked st <-> ~KnownMismatch.seip env s j i)).
 { intro A. rewrite <-KnownMismatch.seip_iff.
   exact (PipelineNormal.checker _ _ _ _ L E N
    (conj F (conj I (proj1 (PipelineStoreFault.ordinary _ _ _ _ L E F I) A))) U
    (PipelineWalk.memory _ _ _ _ L E N W)). }
 split.
 - intro A. exact (conj (necessary A) (proj1 (Y (necessary A)) A)).
 - intros [A B]. exact (proj2 (Y A) B).
Qed.
Theorem store25 : StqProtocol.stores (LoadHistory.key x)=true ->
 (PhysicalEvent.passes st 25 <-> FaultStore.safe old st i).
Proof.
 intro K. unfold st. rewrite (PipelineStoreFault.ordinary _ _ _ _ L E F I).
 unfold x,i in K. rewrite (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) in K.
 exact (FaultStore.clear _ _ _ _ L E translation (proj2 (OrdinaryEntry.quiet _ _ _ _ L E F I)) K).
Qed.
Theorem store : StqProtocol.stores (LoadHistory.key x)=true ->
 PipelineStore.inputs env s j i x ->
 (PhysicalChecker.checked st <-> FaultStore.safe old st i /\ ~KnownMismatch.seip env s j i).
Proof.
 intros K U. rewrite <- (store25 K). apply normal. right. right. exact (conj K U).
Qed.
Theorem integer25 : GprPositiveLookup.encoding x ->
 (PhysicalEvent.passes st 25 <-> FetchValid.fault old i=false).
Proof.
 intro K. unfold st. rewrite (PipelineStoreFault.ordinary _ _ _ _ L E F I).
 unfold x,i in K. rewrite (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) in K.
 exact (FaultPage.arithmetic _ _ _ _ L E translation (proj2 (OrdinaryEntry.quiet _ _ _ _ L E F I)) K).
Qed.
Theorem arithmetic : GprPositiveLookup.encoding x ->
 PipelineIntegerReport.distinct_sources s j i x \/ PipelineDirect.free s j i x ->
 (PhysicalChecker.checked st <-> FetchValid.fault old i=false /\ ~KnownMismatch.seip env s j i).
Proof.
 intros K R. rewrite <- (integer25 K). apply normal. left.
 apply PipelineIntegerReport.base;[exact K|].
 destruct R as [D|D];[apply PipelineIntegerReport.share|apply PipelineDirect.independent];exact D.
Qed.
End Report.
End PipelinePageReport.
