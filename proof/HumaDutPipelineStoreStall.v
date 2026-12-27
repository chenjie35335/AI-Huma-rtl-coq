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
From Huma Require Import HumaDutPriority.

From Huma Require Import HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutIrqWinner HumaDutGprOrigin HumaDutGprOriginMatch
 HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineStoreReport.
From Huma Require Import HumaDutPipelineStorePending.
From Huma Require Import HumaDutPipelineStoreInterleave.

From Huma Require Import HumaDutNpcDeepStaTlbStore.
From Huma Require Import HumaDutPipelineWriteStall.
Module PipelineStoreStall.
Definition inputs env:=PipelineStoreInterleave.needs (PipelineWriteStall.clear env) env.
Section Store.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.
Theorem priority :
 (PipelineStoreReport.safe env s j -> NpcDeepStaTlbStore.inputs env s j i) ->
 (PipelineStoreReport.safe env s j -> bitSlice x 20 25<>0 -> inputs env s j i x) ->
 (PipelineStoreReport.ports s j /\ PipelineStoreReport.lanes env s j <-> PipelineStoreReport.safe env s j).
Proof.
 intros R T. apply (PipelineStorePending.priority _ _ _ _ L N E F I K ltac:(intro S0;exact (NpcDeepStaTlbStore.response _ _ _ _ L E ltac:(intros z w A;apply N;lia) F I K S0 (R S0)))).
 intros G B. refine (PipelineStoreInterleave.weaken env s j _ _ (T G B)). intros p n P.
 exact (PipelineWriteStall.sufficient _ _ _ _ _ _ L (StqFastTypeQNoA.plain _ _ _ _ L N) P).
Qed.
End Store.
End PipelineStoreStall.
