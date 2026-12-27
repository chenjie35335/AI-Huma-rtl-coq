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
 HumaDutStateNextProducer HumaDutNpcDeepLdAg.

From Huma Require Import HumaDutPipelineWriteOverlap.

From Huma Require Import HumaDutPipelineWritePressure.
From Huma Require Import HumaDutPipelineWriteDuration HumaDutPipelineWriteMask.
From Huma Require Import HumaDutPipelineWriteCancel HumaDutPipelineWriteCount
 HumaDutNpcDeepLdIqS2Address HumaDutNpcDeepLdIqS2Launch HumaDutPipelineWriteDcl
 HumaDutPipelineWriteHistory.
Module PipelineWriteResource.
Import PipelineWritePressure PipelineWriteDuration.
Definition banks (s:nat->IFF) q j:=exists a b c d,
 (14<=a<18 /\ 14<=b<18 /\ a<>b)%nat /\
 PipelineWriteDcl.returned (fst(s j)) q a /\ PipelineWriteDcl.returned (fst(s j)) q b /\
 PipelineWriteHistory.trail s a q c j /\ PipelineWriteHistory.trail s b q d j /\
 bitSlice (NpcDeepLdIqS2Address.physical (fst(s c)) a) 6 10<>
 bitSlice (NpcDeepLdIqS2Address.physical (fst(s d)) b) 6 10.
Definition exposure env s q j:=exists k p i l t u,
 (14<=i<18 /\ 14<=l<18 /\ k<=u /\ u+5<=t /\ t+3<=p /\ p<=j)%nat /\
 blocked env s i q k p /\ claimed env s l q p /\
 LdOwnerUpdate.allocated (fst(s t)) q=true /\ PipelineWriteMask.cancelled s k u q /\
 (forall b,(k<=b<t)%nat -> ~PipelineWriteWindow.interrupt (fst(s b)) q) /\
 uninterrupted s q k j /\ congested s i k p /\ PipelineWriteCount.capacity s u q t /\ banks s q j.

Lemma reduce init env s j q:DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 0<=q<64 -> PipelineWriteOverlap.pending s q j -> exposure env s q j.
Proof.
 intros L N Q O.
 destruct (PipelineWriteCancel.reduce _ _ _ _ _ L N Q O) as (k&p&i&l&t&u&T&B&C&A&K&R&W&D).
 pose proof (PipelineWriteCount.limit _ _ _ _ q u t L N Q ltac:(lia)
   (proj2 (proj2 (proj2 (proj2 B)) (S u) ltac:(lia))) A (proj1 K)) as Y.
 pose proof (proj1 Y) as Z. unfold PipelineWriteCount.need in Z.
 exists k,p,i,l,t,u. split;[lia|].
 refine (conj B (conj C (conj A (conj K (conj R (conj W (conj D (conj Y _)))))))).
 destruct O as (r&v&a&b&[I [U [E _]]]&X&F&_).
 destruct j as [|j];[lia|].
 destruct (NpcDeepLdIqS2Launch.separate _ _ _ _ _ _ _ _ L I U E X F) as (c&d&Z0).
 exists a,b,c,d. exact (conj (conj I (conj U E)) (conj X (conj F Z0))).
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
End PipelineWriteResource.
