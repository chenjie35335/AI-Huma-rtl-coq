From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutEdge HumaDutStqProtocol HumaDutLoadHistory HumaDutGprOrigin
 HumaDutGprOriginMatch HumaDutSlots HumaDutStqStaStage HumaDutPipelineStoreReport
 HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge HumaDutNpcDeepStaTlbStore
 HumaDutPriority HumaDutStqFastTypeQNoA HumaDutIrqWinner HumaDutPipelineStoreStall HumaDutCsrEvent.

From Huma Require Import HumaDutNpcDeepStaTlbRetire HumaDutStqStaReg HumaDutSeqCompare.
From Huma Require Import HumaDutNpcDeepStaTlbOperand HumaDutNpcDeepStaTlbDispRetire.
Module NpcDeepStaTlbBase.
Import Bus NpcDeepStaTlbStore StqFastTypeQBPayload StqFastTypeQBPayloadAge NpcDeepStaTlbRetire NpcDeepStaTlbOperand.
Definition inputs env s j i:=
 forall a b,span env s j i a b ->
 forall m p,last (sta env s j i) a j m p -> StqStaStage.member_port p ->
 trigger env s m p -> links s j i m p ->
 forall k n,(S m<=k<j)%nat -> selected env s j i k n ->
 (witness env s j k n \/ forall l,issued env s j i a b m l -> StqStaReg.sent (fst(s m)) l StqStaReg.base=SeqCompare.a (fst(s(S j)))) /\
 NpcDeepStaTlbRetire.translated s j i k n.
Section Store.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.
Theorem reduce : StqFastTypeQNoA.rv32im s j ->
 PipelineStoreReport.safe env s j -> inputs env s j i -> NpcDeepStaTlbOperand.inputs env s j i.
Proof.
 intros N S0 D a b B m p M P T X k n R Y.
 destruct (D a b B m p M P T X k n R Y) as [[W|G] Z];[exact (conj (or_introl W) Z)|].
 split;[right|exact Z]. intros l H. split;[exact (G l H)|].
 destruct H as (Q&_&_&_&t&J&U&V). subst a.
 exact (NpcDeepStaTlbDispRetire.equal _ _ _ _ L E N F I K t b m l S0 B ltac:(lia) Q U V).
Qed.
Theorem passes : StqFastTypeQNoA.rv32im s j ->
 PipelineStoreReport.safe env s j -> inputs env s j i -> PhysicalEvent.passes st 21.
Proof.
 intros N S0 Y. exact (NpcDeepStaTlbOperand.passes _ _ _ _ L E F I K N S0 (reduce N S0 Y)).
Qed.
Theorem priority : StqFastTypeQNoA.rv32im s (S j) ->
 (PipelineStoreReport.safe env s j -> inputs env s j i) ->
 (PipelineStoreReport.safe env s j -> bitSlice x 20 25<>0 -> PipelineStoreStall.inputs env s j i x) ->
 (PipelineStoreReport.ports s j /\ PipelineStoreReport.lanes env s j <-> PipelineStoreReport.safe env s j).
Proof.
 intros N R T. pose proof (DutEdge.previous _ _ _ _ L) as J.
 assert (A:StqFastTypeQNoA.rv32im s j) by (intros z w Z; apply N;lia).
 exact (NpcDeepStaTlbRetire.priority _ _ _ _ L K E F I N
   (fun S0=>NpcDeepStaTlbOperand.reduce _ _ _ _ _ J (StqFastTypeQNoA.plain _ _ _ _ J A)
     (reduce A S0 (R S0))) T).
Qed.
End Store.
End NpcDeepStaTlbBase.
