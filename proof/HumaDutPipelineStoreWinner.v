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
From Huma Require Import HumaDutPipelineEpochRound HumaDutPipelineEpochPorts
 HumaDutPipelineEpochThird HumaDutPipelineEpochRest HumaDutPipelineEpochRapid
 HumaDutPipelineEpochFive HumaDutPipelineWriteContest HumaDutPipelineStoreEpoch
 HumaDutNpcDeepStaTlbBase HumaDutPipelineWriteStampSource.
From Huma Require Import HumaDutPipelineEpochIssued HumaDutNpcDeepStaTlbRsStore.
From Huma Require Import HumaDutPipelineEpochBoot.
From Huma Require Import HumaDutPipelineEpochMixed.
From Huma Require Import HumaDutPipelineStoreRound HumaDutPipelineEpochDir
 HumaDutFrame HumaDutPipelineWakeFind HumaDutPipelineEpochOrder.
Module PipelineStoreWinner.
Definition mixed env s q j:=exists i l k r,
 PipelineEpochMixed.pair env s q j i l k r /\
 let st:=fst(s(S j)) in
 PipelineEpochDir.rs_dir st i=negb (PipelineEpochDir.wbd_l2 st i) /\
 PipelineEpochDir.rs_dir st l=negb (PipelineEpochDir.wbd_l2 st l) /\
 ((S(S j)<52)%nat -> PipelineEpochOrder.charged env s q k i r).
Lemma select init env s j q:
 DutTrace.legal init env s (S j) -> PipelineEpochMixed.clash env s q j -> mixed env s q j.
Proof.
 intros L (i&l&k&r&W). exists i,l,k,r. split;[exact W|].
 destruct W as ((I&A&_&B&_&C&_)&_&_&_&_&_&_&_&_&_&O).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 split;[exact (PipelineEpochDir.active _ _ q i H ltac:(lia) A)|].
 split;[exact (PipelineEpochDir.active _ _ q l H B C)|].
 intros T. destruct O as [F|[_ J]];[exact F|lia].
Qed.
Definition clear env (s:nat->IFF) p n:=forall j q,p=S(S j) -> 0<=q<64 ->
 NpcDeepLdAg.sent (fst(s p)) q=true -> LdOwnerRead.index (fst(s p)) q=Z.of_nat n ->
 NpcDeepLdKeep.state (fst(s p)) q=9 ->
 PipelineWriteResource.exposure env s q (S j) -> PipelineWriteStall.schedule env s q (S j) ->
 mixed env s q j \/ (PipelineEpochIssued.confirmed env s q j /\
 (52<=p)%nat /\ ((59<=p)%nat \/ PipelineStoreRound.early s q p)) -> False.
Lemma refine_write init env s h p n:DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h ->
 (p<=h)%nat -> clear env s p n -> PipelineStoreRound.clear env s p n.
Proof.
 intros L N T C j q J Q V I B O R W. apply (C j q J Q V I B O R).
 destruct W as [(i&l&X)|Y];[left|right;exact Y].
 subst p. pose proof (WbRobRetained.prefix _ _ _ _ (S(S j)) L T) as P.
 apply (select _ _ _ _ _ (DutEdge.previous _ _ _ _ P)).
 exact (PipelineEpochMixed.mixed _ _ _ _ _ _ _ P ltac:(intros a b Y;apply N;lia) Q B X).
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
 (PipelineStoreReport.safe env s j -> NpcDeepStaTlbRsStore.inputs env s j i) ->
 (PipelineStoreReport.safe env s j -> bitSlice x 20 25<>0 -> inputs env s j i x) ->
 (PipelineStoreReport.ports s j /\ PipelineStoreReport.lanes env s j <-> PipelineStoreReport.safe env s j).
Proof.
 intros R T. pose proof (StqFastTypeQNoA.plain _ _ _ _ L N) as A.
 apply (PipelineStoreRound.priority _ _ _ _ L N E F I K R).
 intros G B Z t b D k l V p n u P W.
 refine (refine_write _ _ _ _ _ _ L A _ (T G B Z t b D k l V p n u P W)).
 pose proof (proj1 V). unfold PipelineWakeFind.stamp. destruct (u<?4)%nat;lia.
Qed.
End Store.
End PipelineStoreWinner.
