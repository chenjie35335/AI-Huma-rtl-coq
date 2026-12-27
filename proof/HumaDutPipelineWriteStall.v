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
 HumaDutPipelineWriteBranch HumaDutPipelineWriteConflict HumaDutLoadCore.
From Huma Require Import HumaDutPipelineWriteFault HumaDutPipelineWriteClass
 HumaDutPipelineWriteBacklog HumaDutPipelineWriteVolume HumaDutPipelineLoadPending.
Module PipelineWriteStall.
Import LoadLogic PipelineWriteResource StateNextProducer PipelineWriteFault.
Definition schedule env s q j:=exists k p i l t u,
 (14<=i<18 /\ 14<=l<18 /\ k<=u /\ u+5<=t /\ t+3<=p /\ p<=j)%nat /\
 blocked env s i q k p /\ claimed env s l q p /\ PipelineWriteMask.cancelled s k u q /\
 LdOwnerUpdate.allocated (fst(s t)) q=true /\
 PipelineWriteService.profile s u t q /\
 (flag (fst(s u)) 236994=true ->
   (List.length (PipelineWriteBranch.slots (fst(s u)) q)<6*(t-u-4))%nat) /\
 (flag (fst(s u)) 89879=true -> PipelineWriteVolume.cost s u i /\
   ((i<17)%nat -> PipelineWriteBacklog.run s u i) /\
   (i=14%nat -> PipelineWriteBacklog.delayed s (S u) 6)).
Lemma history init env s h q:DutTrace.legal init env s h ->
 StqFastTypeQPlain.no_atomic s h -> 0<=q<64 -> demand env s q h -> schedule env s q h.
Proof.
 intros L N Q (k&p&i&l&t&u&T&B&C&K&A&F&D).
 exists k,p,i,l,t,u. refine (conj T (conj B (conj C (conj K (conj A (conj F (conj D _))))))).
 intro G. pose proof (PipelineWriteVolume.required _ _ _ _ L N q i l p t u k Q ltac:(lia) B C A G) as W.
 split;[exact W|]. split.
 - intro. exact (PipelineWriteBacklog.pressure _ _ _ _ u i L ltac:(lia) ltac:(lia) W).
 - intros ->. exact (PipelineWriteBacklog.six _ _ _ _ u L ltac:(lia) W).
Qed.
Definition clear env (s:nat->IFF) p n := forall j q,p=S(S j) -> 0<=q<64 -> NpcDeepLdAg.sent (fst(s p)) q=true ->
 LdOwnerRead.index (fst(s p)) q=Z.of_nat n -> NpcDeepLdKeep.state (fst(s p)) q=9 ->
 exposure env s q (S j) -> ~schedule env s q (S j).
Lemma sufficient init env s h p n:DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h ->
 (p<=h)%nat -> clear env s p n -> PipelineLoadPending.clear s p n.
Proof.
 intros L N T C. apply (PipelineWriteResource.sufficient _ _ _ _ _ _ L N T).
 intros j q J Q V I B O. apply (C _ _ J Q V I B O).
 pose proof (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia)) as P.
 assert (R:StqFastTypeQPlain.no_atomic s (S j)) by (intros u b Z;apply N;lia).
 exact (history _ _ _ _ _ P R Q (trace _ _ _ _ _ P R Q O)).
Qed.
Theorem classify init env s h p a n m x y :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (p<h)%nat -> a<>0 ->
 issued (fst(s p)) n a x -> issued (fst(s p)) m a y ->
 n=m /\ (x=y \/ exists j q,p=S(S j) /\ collision s p n a x y q /\
 exposure env s q (S j) /\ schedule env s q (S j) /\
 (mismatch s p n a x y \/ forall i l,pair (fst(s(S j))) q i l ->
 current (fst(s(S j))) q i=current (fst(s(S j))) q l)).
Proof.
 intros L N T A X Y.
 destruct (PipelineWriteResource.compare _ _ _ _ _ _ _ _ _ _ L N T A X Y) as [D E].
 split;[exact D|]. subst m. destruct (Z.eq_dec x y) as [B|B];[left;assumption|].
 destruct E as [E|(j&q&J&Q&V&I&W&O)];[contradiction|].
 pose proof (WbRobRetained.prefix _ _ _ _ (S p) L ltac:(lia)) as P.
 assert (R:StqFastTypeQPlain.no_atomic s (S p)) by (intros u b Z;apply N;lia).
 assert (F:collision s p n a x y q).
 { destruct X as [X|X],Y as [Y|Y].
   - exfalso. exact (B (PipelineWriteConflict.arithmetic _ _ _ _ _ _ _ _ _ P R X Y)).
   - exfalso. exact (PipelineWriteConflict.distinct _ _ _ _ _ _ _ _ _ P R X Y).
   - exfalso. exact (PipelineWriteConflict.distinct _ _ _ _ _ _ _ _ _ P R Y X).
   - exact (conj A (conj B (conj X (conj Y (conj Q (conj V (conj I W))))))). }
 right. exists j,q. refine (conj J (conj F (conj O (conj _ _)))).
 - pose proof (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia)) as P0.
   assert (R0:StqFastTypeQPlain.no_atomic s (S j)) by (intros u b Z;apply N;lia).
   exact (history _ _ _ _ _ P0 R0 Q (trace _ _ _ _ _ P0 R0 Q O)).
 - destruct (PipelineWriteClass.choose (fst(s(S j))) q) as [(i&l&H)|H].
   + left. exists j,q,i,l. exact (conj J (conj F H)).
   + right. exact H.
Qed.
End PipelineWriteStall.
