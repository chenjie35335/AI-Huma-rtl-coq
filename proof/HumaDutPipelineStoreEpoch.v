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

From Huma Require Import HumaDutPipelineWriteStall.
From Huma Require Import HumaDutPipelineEpochCost HumaDutPipelineEpochLimit
 HumaDutPipelineEpochForty HumaDutPipelineEpochBank HumaDutPipelineWriteClass
 HumaDutPipelineWriteCurrent HumaDutPipelineWriteStampPair HumaDutPipelineWriteResource
 HumaDutWbRobRetained HumaDutStqFastTypeQPlain HumaDutNpcDeepLdKeep HumaDutLdOwnerRead
 HumaDutNpcDeepLdAg HumaDutNpcDeepStaTlbRetire HumaDutNpcDeepStaTlbOperand HumaDutEdge.
Module PipelineStoreEpoch.
Definition history env s q j:=exists k r i l,
 PipelineWriteStampPair.ordered env s q j k r i l /\
 PipelineEpochLimit.bounds env s q i k r /\ PipelineEpochForty.cost s q i k r /\
 PipelineEpochBank.burden s i k j /\ PipelineEpochBank.burden s l r j.
Lemma from_banks init env s q j:DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 0<=q<64 -> PipelineWriteResource.banks s q (S j) -> PipelineWriteCurrent.all_live (fst(s(S j))) q ->
 history env s q j.
Proof.
 intros P NA Q D A.
 destruct (PipelineWriteStampPair.histories _ _ _ _ _ P NA D A) as (k&r&i&l&W&X&Z).
 pose proof (PipelineEpochLimit.measured _ _ _ _ _ _ _ _ _ P NA Q W X) as M.
 pose proof W as ([I0 [U [_ [_ J]]]]&F&G&H&D0&_).
 pose proof (PipelineEpochBank.period _ _ _ _ _ _ _ P I0 X F (proj1 H)) as A0.
 pose proof (PipelineEpochBank.period _ _ _ _ _ _ _ P U Z G (proj1 D0)) as A1.
 exists k,r,i,l. refine (conj W (conj M (conj _ (conj A0 A1)))).
 destruct M as (m&R0&E&L0&_). exists m. refine (conj R0 (conj E (conj L0 _))).
 destruct (PipelineEpochCost.count _ _ _ _ (13*Z.to_nat m)%nat A0 ltac:(lia)) as (xs&H0&H1&Y0).
 exists xs. split;[exact H0|]. split;[exact H1|].
 intros z W0. destruct (Y0 z W0) as [T0 E0]. split;[lia|exact E0].
Qed.
Definition clear env (s:nat->IFF) p n:=forall j q,p=S(S j) -> 0<=q<64 ->
 NpcDeepLdAg.sent (fst(s p)) q=true -> LdOwnerRead.index (fst(s p)) q=Z.of_nat n ->
 NpcDeepLdKeep.state (fst(s p)) q=9 ->
 PipelineWriteResource.exposure env s q (S j) -> PipelineWriteStall.schedule env s q (S j) ->
 (exists i l,PipelineWriteClass.mixed (fst(s(S j))) q i l) \/ history env s q j -> False.
Lemma refine_write init env s h p n:DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h ->
 (p<=h)%nat -> clear env s p n -> PipelineWriteStall.clear env s p n.
Proof.
 intros L N T C j q J Q V I B O R. apply (C j q J Q V I B O R).
 destruct (PipelineWriteClass.choose (fst(s(S j))) q) as [Y|Y];[left;exact Y|right].
 pose proof (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia)) as P.
 assert (NA:StqFastTypeQPlain.no_atomic s (S j)) by (intros a b X;apply N;lia).
 subst p. pose proof (PipelineWriteCurrent.uniform _ _ _ _ _
   (WbRobRetained.prefix _ _ _ _ (S(S j)) L T) Q B Y) as A.
 destruct O as (k0&r0&i0&l0&t&u&_&_&_&_&_&_&_&_&_&D).
 exact (from_banks _ _ _ _ _ P NA Q D A).
Qed.
Definition inputs env:=PipelineStoreInterleave.needs (clear env) env.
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
 (PipelineStoreReport.safe env s j -> NpcDeepStaTlbOperand.inputs env s j i) ->
 (PipelineStoreReport.safe env s j -> bitSlice x 20 25<>0 -> inputs env s j i x) ->
 (PipelineStoreReport.ports s j /\ PipelineStoreReport.lanes env s j <-> PipelineStoreReport.safe env s j).
Proof.
 intros R T. pose proof (StqFastTypeQNoA.plain _ _ _ _ L N) as A.
 apply (PipelineStorePending.priority _ _ _ _ L N E F I K).
 - intros G. refine (NpcDeepStaTlbRetire.address _ _ _ _ L K E F I ltac:(intros a b Y;apply N;lia) G _).
   exact (NpcDeepStaTlbOperand.reduce _ _ _ _ _ (DutEdge.previous _ _ _ _ L) ltac:(intros a b Y;apply A;lia) (R G)).
 - intros G B. refine (PipelineStoreInterleave.weaken env s j _ _ (T G B)).
   intros p n P W. exact (PipelineWriteStall.sufficient _ _ _ _ _ _ L A P (refine_write _ _ _ _ _ _ L A P W)).
Qed.
End Store.
End PipelineStoreEpoch.
