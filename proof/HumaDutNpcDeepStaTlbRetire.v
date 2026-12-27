From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutEdge HumaDutStqStaMode HumaDutStqProtocol HumaDutLoadHistory
 HumaDutGprOrigin HumaDutGprOriginMatch HumaDutSlots HumaDutStqStaStage
 HumaDutPipelineStoreReport HumaDutPipelineSv32Store HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge
 HumaDutNpcDeepStaTlbMap HumaDutNpcDeepStaTlbStore HumaDutNpcDeepStaTlbRecord
 HumaDutNpcDeepStaTlbWitness HumaDutNpcDeepStaTlbLookup HumaDutNpcDeepStaTlbStable HumaDutNpcDeepStaTlbLane
 HumaDutPriority HumaDutStqFastTypeQNoA HumaDutIrqWinner HumaDutPipelineAddress
 HumaDutPipelineStoreStall HumaDutStqStaWitness HumaDutCsrEvent.
Import NpcDeepStaTlbLane.
Module NpcDeepStaTlbRetire.
Import Bus NpcDeepStaTlbMap NpcDeepStaTlbStore StqFastTypeQBPayload StqFastTypeQBPayloadAge.
Definition witness env s j k n:=
 match_va env s j k n \/ StqStaWitness.request_path env s k (path_at n) (fst(s(S j))).
Definition translated (s:nat->IFF) j i k n:=
 StqStaMode.direct (fst(s j))=false ->
 leaf (fst(s j)) i (fst(s k)) n \/
 NpcDeepStaTlbRecord.origin s j i k n \/ NpcDeepStaTlbWitness.isolated s j i k n.
Definition inputs env s j i:=
 forall a b,span env s j i a b ->
 forall m p,last (sta env s j i) a j m p -> StqStaStage.member_port p ->
 trigger env s m p -> links s j i m p ->
 forall k n,(S m<=k<j)%nat -> selected env s j i k n ->
 witness env s j k n /\ translated s j i k n.
Lemma lookup init env s j i:
 DutTrace.legal init env s (S j) -> inputs env s j i -> NpcDeepStaTlbLookup.inputs env s j i.
Proof.
 intros L X a b B m p A U T G k n R Y.
 destruct (X a b B m p A U T G k n R Y) as [V Z].
 split;[|split;[|exact Z]].
 - destruct V as [V|V];[exact V|]. destruct (Frame.at_edge _ _ _ _ L) as [d H].
   exact (StqStaWitness.request_ok _ _ H _ _ _ _ V).
 - destruct B as [[C _] [[P _] _]]. destruct A as [[M _] _].
   exact (NpcDeepStaTlbStable.stable init env s j a k _ (DutEdge.previous _ _ _ _ L) C ltac:(lia)).
Qed.
Section Store.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.
Theorem reduce : PipelineStoreReport.safe env s j -> inputs env s j i -> NpcDeepStaTlbStore.inputs env s j i.
Proof.
 intros S0 Y. exact (NpcDeepStaTlbRecord.reduce _ _ _ _ L S0
    (NpcDeepStaTlbWitness.reduce _ _ _ _ L S0 K
      (NpcDeepStaTlbLookup.reduce _ _ _ _ L S0 K (lookup _ _ _ _ _ L Y)))).
Qed.
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Theorem address : StqFastTypeQNoA.rv32im s j ->
 PipelineStoreReport.safe env s j -> inputs env s j i -> PipelineAddress.response_ok env s j i.
Proof.
 intros N S0 Y. exact (NpcDeepStaTlbStore.response _ _ _ _ L E N F I K S0 (reduce S0 Y)).
Qed.
Theorem passes : StqFastTypeQNoA.rv32im s j ->
 PipelineStoreReport.safe env s j -> inputs env s j i -> PhysicalEvent.passes (fst(s(S j))) 21.
Proof.
 intros N S0 Y. destruct S0 as (A&B&C).
 refine (PipelineSv32Store.priority _ _ _ _ L E N F I K 21 A B C ltac:(lia) _ ltac:(discriminate)).
 intro. exact (address N (conj A (conj B C)) Y).
Qed.
Theorem priority : StqFastTypeQNoA.rv32im s (S j) ->
 (PipelineStoreReport.safe env s j -> inputs env s j i) ->
 (PipelineStoreReport.safe env s j -> bitSlice x 20 25<>0 -> PipelineStoreStall.inputs env s j i x) ->
 (PipelineStoreReport.ports s j /\ PipelineStoreReport.lanes env s j <-> PipelineStoreReport.safe env s j).
Proof.
 intros N R T. exact (PipelineStoreStall.priority _ _ _ _ L N E F I K (fun S0=>reduce S0 (R S0)) T).
Qed.
End Store.
End NpcDeepStaTlbRetire.
