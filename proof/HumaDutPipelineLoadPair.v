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

Import Bus.

From Huma Require Import HumaDutPipelineWriteDcl.

From Huma Require Import HumaDutLdOwnerRead HumaDutPipelineWriteFault HumaDutNpcDeepLdIqS2Address.
Import NpcDeepLdIqS2Address.

From Huma Require Import HumaDutPipelineWriteStampSource HumaDutPipelineWriteCurrent HumaDutPipelineWriteContest
 HumaDutPipelineWriteResource HumaDutPipelineWriteBurstTrace HumaDutPipelineWriteEpisode
 HumaDutNpcDeepLdIqS2Priority HumaDutStqFastTypeQPlain HumaDutWbRobRetained HumaDutStateNextProducer.

From Huma Require Import HumaDutPipelineEpochWinner HumaDutPipelineEpochMixed
 HumaDutPipelineWriteStampPair HumaDutPipelineEpochForty HumaDutPipelineEpochCount
 HumaDutPipelineStoreRound.
Module PipelineLoadPair.
Import PipelineWriteStampSource PipelineWriteContest PipelineWriteStampPair.
Definition wrapped env s q j i l:=exists k r m,
 ordered env s q j k r i l /\ tracked s q j i k /\ tracked s q j l r /\
 1<=m /\ PipelineEpochCount.count s q k r=16*m /\ 40*m<=Z.of_nat (r-k) /\
 (52<=S(S j))%nat /\ ((59<=S(S j))%nat \/ PipelineStoreRound.early s q (S(S j))).
Definition origin env s q j i l:=
 if PipelineWriteFault.current (fst(s(S j))) q i
 then wrapped env s q j i l \/ wrapped env s q j l i
 else exists k r,PipelineEpochMixed.pair env s q j i l k r.
Lemma lap init env s j q k r i l:
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 ordered env s q j k r i l -> tracked s q j i k -> tracked s q j l r -> wrapped env s q j i l.
Proof.
 intros L N Q O A B.
 destruct (PipelineEpochForty.interval _ _ _ _ _ _ _ _ _ L N Q O) as (m&M&C&D).
 exists k,r,m. exact (conj O (conj A (conj B (conj M (conj C (conj D
    (PipelineStoreRound.bound _ _ _ _ _ _ _ _ _ L N Q O A))))))).
Qed.
Theorem necessary init env s j q i l:
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 (14<=i<l)%nat -> PipelineWriteDcl.returned (fst(s(S j))) q i ->
 PipelineEpochWinner.winner (fst(s(S j))) q l -> origin env s q j i l.
Proof.
 intros L N Q W X Win. unfold origin.
 destruct (PipelineWriteFault.current _ _ _) eqn:H.
 2:{ exact (PipelineEpochMixed.ranked _ _ _ _ _ _ _ L N Q (conj W (conj X (conj H Win)))). }
 destruct Win as (J&_&Y&B&_).
 assert (I:(14<=i<18)%nat) by lia.
 destruct (tracking _ _ _ _ _ _ L I X H) as (k&U&U1).
 destruct (tracking _ _ _ _ _ _ L J Y B) as (r&V&V1).
 pose proof U as [[T _] [C [_ [F M]]]]. pose proof V as [[R _] [P [_ [G Z0]]]].
 assert (E:k<>r) by (intros ->;pose proof (one _ _ _ _ L N i l q r ltac:(lia) C P);lia).
 pose proof (NpcDeepLdIqS2Priority.separate _ _ _ _ _ _ _ _ L I J ltac:(lia) X Y) as Z.
 rewrite (NpcDeepLdIqS2Address.bank _ _ I),(NpcDeepLdIqS2Address.bank _ _ J),F,G in Z.
 destruct (Nat.lt_ge_cases k r).
 - left. refine (lap _ _ _ _ _ _ _ _ _ L N Q _ U1 V1). split;[lia|].
   exact (conj X (conj Y (conj U (conj V (conj Z (eq_trans M (eq_sym Z0))))))).
 - right. refine (lap _ _ _ _ _ _ _ _ _ L N Q _ V1 U1). split;[lia|].
   exact (conj Y (conj X (conj V (conj U (conj (fun Q=>Z (eq_sym Q)) (eq_trans Z0 (eq_sym M))))))).
Qed.
End PipelineLoadPair.
