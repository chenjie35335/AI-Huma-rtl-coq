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

From Huma Require Import HumaDutPipelineWriteResource HumaDutLoadCore.
From Huma Require Import HumaDutPipelineWriteFault HumaDutPipelineLoadPending.
From Huma Require Import HumaDutPipelineWriteStart HumaDutPipelineWriteBurst.

From Huma Require Import HumaDutPipelineWriteBurstTrace HumaDutPipelineWritePeriod HumaDutPipelineWriteFetch.
Module PipelineWriteEpisode.
Import LoadLogic PipelineWriteResource StateNextProducer PipelineWriteFault PipelineWriteBurstTrace.
Definition episode env s q j:=exists k p i l t u a f b,
 (14<=i<18 /\ 14<=l<18 /\ k<=u /\ u+2<=a /\ a+3<=t /\ t+3<=p /\ p<=j)%nat /\
 blocked env s i q k p /\ claimed env s l q p /\ PipelineWriteMask.cancelled s k u q /\
 LdOwnerUpdate.allocated (fst(s t)) q=true /\
 PipelineWriteStart.first s u a /\ PipelineWriteFetch.trace s u a f b /\
 (flag (fst(s u)) 236994=true -> PipelineWritePeriod.period s u q a i) /\
 (flag (fst(s u)) 89879=true -> PipelineWriteBurst.paced s u a i).
Lemma refine_burst init env s h q:DutTrace.legal init env s h ->
 StqFastTypeQPlain.no_atomic s h -> burst env s q h -> episode env s q h.
Proof.
 intros L N (k&p&i&l&t&u&T&B&C&K&A&(a&f&b&F&R&M&_)&_&W&_).
 pose proof (proj1 F).
 exists k,p,i,l,t,u,a,f,b.
 split;[lia|]. refine (conj B (conj C (conj K (conj A (conj F (conj R (conj _ (fun G=>W G a F)))))))).
 intro G. exact (PipelineWritePeriod.required _ _ _ _ q i k p u a L N ltac:(lia) B G (proj1 K) F).
Qed.
Definition clear env (s:nat->IFF) p n:=forall j q,p=S(S j) -> 0<=q<64 -> NpcDeepLdAg.sent (fst(s p)) q=true ->
 LdOwnerRead.index (fst(s p)) q=Z.of_nat n -> NpcDeepLdKeep.state (fst(s p)) q=9 ->
 exposure env s q (S j) -> burst env s q (S j) -> ~episode env s q (S j).
Lemma sufficient init env s h p n:DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h ->
 (p<=h)%nat -> clear env s p n -> PipelineLoadPending.clear s p n.
Proof.
 intros L N T C. apply (PipelineWriteBurstTrace.sufficient _ _ _ _ _ _ L N T).
 intros j q J Q V I B O D. exact (C _ _ J Q V I B O D (refine_burst _ _ _ _ _
  (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia)) ltac:(intros u b Z;apply N;lia) D)).
Qed.
Theorem classify init env s h p a n m x y :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (p<h)%nat -> a<>0 ->
 issued (fst(s p)) n a x -> issued (fst(s p)) m a y ->
 n=m /\ (x=y \/ exists j q,p=S(S j) /\ collision s p n a x y q /\
 exposure env s q (S j) /\ burst env s q (S j) /\ episode env s q (S j) /\
 (mismatch s p n a x y \/ forall i l,pair (fst(s(S j))) q i l ->
 current (fst(s(S j))) q i=current (fst(s(S j))) q l)).
Proof.

 intros L N T A X Y.
 destruct (PipelineWriteBurstTrace.classify _ _ _ _ _ _ _ _ _ _ L N T A X Y) as [D [E|(j&q&J&F&O&W&R)]].
 - exact (conj D (or_introl E)).
 - split;[exact D|]. right. exists j,q. refine (conj J (conj F (conj O (conj W (conj _ R))))).
   exact (refine_burst _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia))
     ltac:(intros u b Z;apply N;lia) W).
Qed.
End PipelineWriteEpisode.
