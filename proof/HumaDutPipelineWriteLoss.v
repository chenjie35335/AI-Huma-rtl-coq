From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutPipelineWriteDcl.

From Huma Require Import HumaDutPipelineWritePort.
Import PipelineWritePort.

From Huma Require Import HumaDutPipelineWriteAgain.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutPipelineWriteSpell HumaDutStqFastTypeQPlain HumaDutNpcDeepLdKeep
 HumaDutLdOwnerRead.
Import PipelineWriteSpell.
From Huma Require Import HumaDutPipelineWriteContest.
Import PipelineWriteContest.
From Huma Require Import HumaDutPipelineWriteDescent HumaDutPipelineWriteOverlap
 HumaDutPipelineLoadPending HumaDutStateNextProducer HumaDutNpcDeepLdAg.
Import PipelineWriteDescent.
From Huma Require Import HumaDutPipelineWriteChain.
Import PipelineWriteChain.
Module PipelineWriteLoss.
Definition connected env s q j:=exists p,(p<=j)%nat /\ loss env s q p /\ continuous s q p j.
Definition risk env s q j:=exists p,(p<=j)%nat /\ loss env s q p.
Definition launched env s i q k j:=born env s i q k /\
 (k=j \/ blocked env s i q k j).
Lemma real init env s j i q:
 DutTrace.legal init env s j -> (14<=i<18)%nat -> (0<j)%nat ->
 PipelineWriteDcl.returned (fst(s j)) q i ->
 exists k,launched env s i q k j.
Proof.
 intros L I J R. destruct j as [|j];[lia|].
 destruct (PipelineWritePort.previous _ _ _ _ _ _ L I R) as [A B].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (PipelineWriteSpell.cell _ _ _ _ i q L I J
   (conj (PipelineWriteAgain.active _ _ _ H I A) B)) as [M|[_ [k K]]].
 - exists (S j). exact (conj M (or_introl eq_refl)).
 - exists k. exact (conj (proj1 K) (or_intror K)).
Qed.
Lemma order env s q k p i l j:
 (14<=i<18 /\ 14<=l<18 /\ k<p)%nat -> launched env s i q k j -> launched env s l q p j ->
 (p<=j)%nat /\ clash env s q p /\ continuous s q p j.
Proof.
 intros [I [U T]] [_ K] [B P].
 assert (X:(p<=j)%nat) by (destruct P as [E|(_&_&E&_)];lia).
 split;[exact X|]. split.
 2: { destruct P as [P|P];[subst p;intros t V;lia|exact (segment _ _ _ _ _ _ U P)]. }
 exists k,i,l. split;[auto|]. split;[|exact (claim _ _ _ _ _ B)].
 destruct K as [E|K];[lia|exact (restrict _ _ _ _ _ _ p K ltac:(lia))].
Qed.
Theorem connect init env s j q:DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 0<=q<64 -> PipelineWriteOverlap.pending s q j -> connected env s q j.
Proof.
 intros L N Q (a&b&i&l&[I [U [D _]]]&A&B&K&_).
 assert (J:(0<j)%nat) by (pose proof (proj1 K);lia).
 destruct (real _ _ _ _ _ _ L I J A) as [k X].
 destruct (real _ _ _ _ _ _ L U J B) as [p Y].
 assert (V:exists r,(r<=j)%nat /\ clash env s q r /\ continuous s q r j).
 { destruct (Nat.lt_trichotomy k p) as [T|[T|T]].
   - exists p. exact (order _ _ q k p i l j ltac:(lia) X Y).
   - subst p. exfalso. apply D. assert (P:(k<=j)%nat) by (destruct X as [_ [E|(_&_&E&_)]];lia).
     exact (one _ _ _ _ L N i l q k ltac:(lia) (claim _ _ _ _ _ (proj1 X)) (claim _ _ _ _ _ (proj1 Y))).
   - exists k. exact (order _ _ q p k l i j ltac:(lia) Y X). }
 destruct V as (r&T&C&V).
 destruct (PipelineWriteDescent.earliest _ _ _ _ L N q r Q T C) as (m&W&Z&R).
 exists m. split;[lia|exact (conj Z (joined _ _ _ _ _ R V))].
Qed.
Theorem reduce init env s j q:DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 0<=q<64 -> PipelineWriteOverlap.pending s q j -> risk env s q j.
Proof.
 intros L N Q K. destruct (connect _ _ _ _ _ L N Q K) as (m&W&Z&_).
 exists m. split;assumption.
Qed.
Definition clear env (s:nat->IFF) p n := forall j q,p=S(S j) -> 0<=q<64 -> NpcDeepLdAg.sent (fst(s p)) q=true ->
 LdOwnerRead.index (fst(s p)) q=Z.of_nat n -> NpcDeepLdKeep.state (fst(s p)) q=9 ->
 ~risk env s q (S j).
Lemma sufficient init env s h p n:DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h ->
 (p<=h)%nat -> clear env s p n -> PipelineLoadPending.clear s p n.
Proof.
 intros L N T C j q J Q V I B X. apply (C _ _ J Q V I B).
 exact (reduce _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia))
   ltac:(intros u b P;apply N;lia) Q X).
Qed.
Theorem compare init env s h p a n m x y :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (p<h)%nat -> a<>0 ->
 StateNextProducer.issued (fst(s p)) n a x -> StateNextProducer.issued (fst(s p)) m a y ->
 n=m /\ (x=y \/ exists j q,p=S(S j) /\ 0<=q<64 /\ NpcDeepLdAg.sent (fst(s p)) q=true /\
   LdOwnerRead.index (fst(s p)) q=Z.of_nat n /\ NpcDeepLdKeep.state (fst(s p)) q=9 /\ risk env s q (S j)).
Proof.
 intros L N T A X Y.
 destruct (PipelineLoadPending.compare _ _ _ _ L N p a n m x y T A X Y) as [D [E|(j&q&J&Q&V&I&B&C)]].
 - exact (conj D (or_introl E)).
 - split;[exact D|]. right. exists j,q. refine (conj J (conj Q (conj V (conj I (conj B _))))).
   exact (reduce _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia)) ltac:(intros u b P;apply N;lia) Q C).
Qed.
End PipelineWriteLoss.
