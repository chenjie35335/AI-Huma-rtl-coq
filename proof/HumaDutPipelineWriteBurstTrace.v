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

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutPipelineWriteSpell HumaDutStqFastTypeQPlain HumaDutNpcDeepLdKeep
 HumaDutLdOwnerRead.
Import PipelineWriteSpell.
From Huma Require Import HumaDutPipelineWriteContest HumaDutLdOwnerUpdate.
Import PipelineWriteContest.
From Huma Require Import HumaDutStateNextProducer HumaDutNpcDeepLdAg.

From Huma Require Import HumaDutPipelineWriteMask.

From Huma Require Import HumaDutPipelineWriteResource HumaDutPipelineWriteService
 HumaDutPipelineWriteBranch HumaDutLoadCore.
From Huma Require Import HumaDutPipelineWriteFault HumaDutPipelineWriteBacklog
 HumaDutPipelineWriteVolume HumaDutPipelineLoadPending.
From Huma Require Import HumaDutPipelineWriteStall HumaDutPipelineWriteStart HumaDutPipelineWriteBurst.
Module PipelineWriteBurstTrace.
Import LoadLogic PipelineWriteResource StateNextProducer PipelineWriteFault.
Definition burst env s q j:=exists k p i l t u,
 (14<=i<18 /\ 14<=l<18 /\ k<=u /\ u+5<=t /\ t+3<=p /\ p<=j)%nat /\
 blocked env s i q k p /\ claimed env s l q p /\ PipelineWriteMask.cancelled s k u q /\
 LdOwnerUpdate.allocated (fst(s t)) q=true /\
 PipelineWriteService.profile s u t q /\
 (flag (fst(s u)) 236994=true ->
   (List.length (PipelineWriteBranch.slots (fst(s u)) q)<6*(t-u-4))%nat) /\
 (flag (fst(s u)) 89879=true ->
   forall a,PipelineWriteStart.first s u a -> PipelineWriteBurst.paced s u a i) /\
 (flag (fst(s u)) 89879=true -> PipelineWriteVolume.cost s u i /\
   ((i<17)%nat -> PipelineWriteBacklog.run s u i) /\
   (i=14%nat -> PipelineWriteBacklog.delayed s (S u) 6)).

Lemma bridge init env s h q:DutTrace.legal init env s h ->
 StqFastTypeQPlain.no_atomic s h -> PipelineWriteStall.schedule env s q h -> burst env s q h.
Proof.
 intros L N (k&p&i&l&t&u&T&B&C&K&A&F&D&W).
 exists k,p,i,l,t,u. refine (conj T (conj B (conj C (conj K (conj A (conj F (conj D (conj _ W)))))))).
 intros G a J. destruct F as (r&f&b&R&Y&M&Z).
 assert (U:(a<=r)%nat).
 { destruct (Nat.le_gt_cases a r) as [E|E];[exact E|].
   pose proof (proj1 R). pose proof (proj1 (proj2 R)) as V. rewrite (proj2 (proj2 J) r ltac:(lia)) in V. discriminate. }
 exact (PipelineWriteBurst.complete _ _ _ _ q i k p u a L N ltac:(lia) B G J).
Qed.
Lemma original env s q h:burst env s q h -> PipelineWriteStall.schedule env s q h.
Proof.
 intros (k&p&i&l&t&u&T&B&C&K&A&F&D&_&W). exists k,p,i,l,t,u.
 exact (conj T (conj B (conj C (conj K (conj A (conj F (conj D W))))))).
Qed.
Definition clear env (s:nat->IFF) p n := forall j q,p=S(S j) -> 0<=q<64 -> NpcDeepLdAg.sent (fst(s p)) q=true ->
 LdOwnerRead.index (fst(s p)) q=Z.of_nat n -> NpcDeepLdKeep.state (fst(s p)) q=9 ->
 exposure env s q (S j) -> ~burst env s q (S j).
Lemma sufficient init env s h p n:DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h ->
 (p<=h)%nat -> clear env s p n -> PipelineLoadPending.clear s p n.
Proof.

 intros L N T C. apply (PipelineWriteStall.sufficient _ _ _ _ _ _ L N T).
 intros j q J Q V I B O D. exact (C _ _ J Q V I B O (bridge _ _ _ _ _
  (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia)) ltac:(intros u b Z;apply N;lia) D)).
Qed.
Theorem classify init env s h p a n m x y :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (p<h)%nat -> a<>0 ->
 issued (fst(s p)) n a x -> issued (fst(s p)) m a y ->
 n=m /\ (x=y \/ exists j q,p=S(S j) /\ collision s p n a x y q /\
 exposure env s q (S j) /\ burst env s q (S j) /\
 (mismatch s p n a x y \/ forall i l,pair (fst(s(S j))) q i l ->
 current (fst(s(S j))) q i=current (fst(s(S j))) q l)).
Proof.

 intros L N T A X Y.
 destruct (PipelineWriteStall.classify _ _ _ _ _ _ _ _ _ _ L N T A X Y) as [D [E|(j&q&J&F&O&W&R)]].
 - exact (conj D (or_introl E)).
 - split;[exact D|]. right. exists j,q. refine (conj J (conj F (conj O (conj _ R)))).
   exact (bridge _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia))
     ltac:(intros u b Z;apply N;lia) W).
Qed.
End PipelineWriteBurstTrace.
