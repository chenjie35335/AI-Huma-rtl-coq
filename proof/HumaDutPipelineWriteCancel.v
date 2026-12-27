From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutPipelineWriteWindow HumaDutWbRobRetained.

From Huma Require Import HumaDutPipelineWriteSpell HumaDutStqFastTypeQPlain HumaDutNpcDeepLdKeep
 HumaDutLdOwnerRead.
Import PipelineWriteSpell.
From Huma Require Import HumaDutPipelineWriteContest HumaDutLdOwnerUpdate.
Import PipelineWriteContest.
From Huma Require Import HumaDutPipelineWriteOverlap HumaDutPipelineLoadPending
 HumaDutStateNextProducer HumaDutNpcDeepLdAg HumaDutNpcDeepLdFlush.

From Huma Require Import HumaDutPipelineRetryKept HumaDutPipelineWriteOverlap.

From Huma Require Import HumaDutPipelineWritePressure HumaDutPipelineWritePause
 HumaDutPipelineRetryDescent HumaDutPipelineRetryGap.
From Huma Require Import HumaDutPipelineWriteDuration HumaDutPipelineWriteMask.
Module PipelineWriteCancel.
Import PipelineWritePressure PipelineWriteDuration.
Definition exposure env s q j:=exists k p i l t u,
 (14<=i<18 /\ 14<=l<18 /\ k<=u /\ u+4<=t /\ t+3<=p /\ p<=j)%nat /\
 blocked env s i q k p /\ claimed env s l q p /\
 LdOwnerUpdate.allocated (fst(s t)) q=true /\ PipelineWriteMask.cancelled s k u q /\
 (forall b,(k<=b<t)%nat -> ~PipelineWriteWindow.interrupt (fst(s b)) q) /\
 uninterrupted s q k j /\ congested s i k p.

Lemma reduce init env s j q:DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 0<=q<64 -> PipelineWriteOverlap.pending s q j -> exposure env s q j.
Proof.
 intros L N Q O.
 destruct (PipelineWriteDuration.reduce _ _ _ _ _ L N Q O) as (k&p&i&l&t&u&T&B&C&A&K&R&W&D).
 pose proof (proj1 (proj1 B)) as J.
 pose proof (dc _ _ _ _ L N i q k ltac:(lia) Q (claim _ _ _ _ _ (proj1 B))) as X.
 destruct (PipelineWriteMask.forced _ _ _ _ k t q L N ltac:(lia) Q (or_intror X) R
   ltac:(intros r Y;exact (proj2 (proj2 (proj2 (proj2 B)) (S r) ltac:(lia)))) A) as [v [V F]].
 destruct (PipelineWritePause.duration _ _ _ _ q i l p t v k L N Q ltac:(lia) B C A (proj1 F)) as [U _].
 exists k,p,i,l,t,v. split;[lia|]. exact (conj B (conj C (conj A (conj F (conj R (conj W D)))))).
Qed.
Definition clear env (s:nat->IFF) p n := forall j q,p=S(S j) -> 0<=q<64 -> NpcDeepLdAg.sent (fst(s p)) q=true ->
 LdOwnerRead.index (fst(s p)) q=Z.of_nat n -> NpcDeepLdKeep.state (fst(s p)) q=9 ->
 ~exposure env s q (S j).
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
   LdOwnerRead.index (fst(s p)) q=Z.of_nat n /\ NpcDeepLdKeep.state (fst(s p)) q=9 /\ exposure env s q (S j)).
Proof.
 intros L N T A X Y.
 destruct (PipelineLoadPending.compare _ _ _ _ L N p a n m x y T A X Y) as [D [E|(j&q&J&Q&V&I&B&C)]].
 - exact (conj D (or_introl E)).
 - split;[exact D|]. right. exists j,q. refine (conj J (conj Q (conj V (conj I (conj B _))))).
   exact (reduce _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia)) ltac:(intros u b P;apply N;lia) Q C).
Qed.
End PipelineWriteCancel.
