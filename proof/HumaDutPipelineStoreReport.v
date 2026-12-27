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

From Huma Require Import HumaDutCsrEvent.

From Huma Require Import HumaDutFaultData HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutIrqWinner HumaDutGprOrigin HumaDutGprOriginMatch
 HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutPipelineStore.
From Huma Require Import HumaDutPipelineFetchReport HumaDutPipelineStoreMasks HumaDutPipelineAddress
 HumaDutPipelineStore HumaDutStqFastTypeQBSingleChecker.

From Huma Require Import HumaDutPipelineStoreStrobe HumaDutPipelineStoreUnique
 HumaDutPipelineSv32Store HumaDutStqFastOutputs HumaDutStoreDecodeData HumaDutLoadAddress.
Module PipelineStoreReport.
Import StqProtocol.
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
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.
Definition safe:=PipelineFetchReport.accepts old i=true /\ FaultData.aligned st /\
 PipelineSv32Store.permit old i=true.
Definition lanes:=
 let off:=LoadAddress.address st mod 4 in
 DutTrace.signal st 103987 1 1 /\ StqFastTypeQBSingleChecker.masks old st i /\
 StqFastOutputs.full old i=StqFastOutputs.strb old i /\
 StqFastOutputs.strb old i=Z.shiftl (Z.ones (bits (raw_key st i)/8)) off /\
 StqFastOutputs.aligned_data old i=
 Z.shiftl (Z.land (StoreDecodeData.rs2 st) (StqFastOutputs.mask old i)) (8*off).
Definition ports:=forall n,(17<=n<=25 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Theorem priority :
 (safe -> PipelineAddress.response_ok env s j i) ->
 (safe -> bitSlice x 20 25=0 \/ PipelineStore.supported env s j i x) ->
 (ports /\ lanes <-> safe).
Proof.
 intros Addr Data. pose proof (PipelineSv32Store.store25 _ _ _ _ L E N F I K) as T.
 split;[intros [P _];exact (proj1 T (P 25%nat ltac:(lia)))|].
 intro S0. pose proof (proj2 T S0) as G. pose proof (Addr S0) as R.
 assert (U:PipelineStore.supported env s j i x).
 { destruct (Data S0) as [Z|W];[|exact W]. right;right;right;left.
   intros a b r h B O Y. contradiction. }
 destruct S0 as (V&A&D). split.
 - intros n Range. destruct (Nat.eq_dec n 25) as [->|J];[exact G|].
   exact (PipelineSv32Store.priority _ _ _ _ L E N F I K n V A D ltac:(lia)
          (fun _=>R) (fun _=>or_intror U)).
 - destruct (PipelineStoreStrobe.strb _ _ _ _ L E N F I K G R) as [Full Strb].
   exact (conj (PipelineStoreMasks.enable _ _ _ _ L E N F I K)
     (conj (PipelineStoreStrobe.masks _ _ _ _ L E N F I K G)
     (conj Full (conj Strb (PipelineStoreStrobe.payload _ _ _ _ L E N F I K G R U))))).
Qed.
Theorem wake :
 (safe -> PipelineAddress.response_ok env s j i) ->
 (safe -> bitSlice x 20 25<>0 -> PipelineStoreUnique.inputs env s j i x) ->
 (ports /\ lanes <-> safe).
Proof.
 intros A B. apply priority;[exact A|]. intro R.
 destruct (Z.eq_dec (bitSlice x 20 25) 0) as [Z|Z];[now left|].
 right. exact (PipelineStoreUnique.supported _ _ _ _ _ _ L (B R Z)).
Qed.
End Report.
End PipelineStoreReport.
