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

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutLdOwnerRead.
From Huma Require Import HumaDutLdOwnerUpdate.
From Huma Require Import HumaDutNpcDeepLdFlush.

From Huma Require Import HumaDutPipelineWriteDc HumaDutNpcDeepLdKeep HumaDutNpcDeepLdAg
 HumaDutStqFastTypeQPlain HumaDutLdOwnerUpdate HumaDutWbRobRetained.
Import NpcDeepLdKeep PipelineWriteDc.
From Huma Require Import HumaDutPipelineWriteHistory HumaDutPipelineWriteWindow
 HumaDutPipelineWriteOverlap HumaDutPipelineWriteDcl HumaDutPipelineLoadPending
 HumaDutStateNextProducer.
Import PipelineWriteHistory PipelineWriteWindow PipelineWriteOverlap.
From Huma Require Import HumaDutPipelineWriteRsMux.
From Huma Require Import HumaDutPipelineWriteCross HumaDutPipelineWriteKilled HumaDutPipelineWriteSteady.
Module PipelineWriteInterleave.
Definition intervening (s:nat->IFF) k t q:=
 (LdOwnerUpdate.allocated (fst(s t)) q=true /\
  exists u,(k<=u<t)%nat /\ NpcDeepLdFlush.killed (fst(s u)) q=true) \/
 (PipelineWriteDc.returned (fst(s t)) q=true /\ exists b,(14<=b<18)%nat /\ PipelineWriteRsMux.response (fst(s t)) q b).
Definition crossed (s:nat->IFF) q j:=exists k p i l t,
 (14<=i<18 /\ 14<=l<18 /\ i<>l /\ k<=t<p)%nat /\
 PipelineWriteDcl.returned (fst(s j)) q i /\ PipelineWriteDcl.returned (fst(s j)) q l /\
 trail s i q k j /\ trail s l q p j /\
 state (fst(s k)) q=2 /\ command (fst(s k)) q /\ state (fst(s p)) q=2 /\
 intervening s k t q /\ (forall u,(k<=u<t)%nat -> ~interrupt (fst(s u)) q).
Theorem reduce init env s j q:DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 0<=q<64 -> pending s q j -> crossed s q j.
Proof.
 intros L N Q D.
 destruct (PipelineWriteCross.reduce _ _ _ _ _ L N Q D)
   as (k&p&i&l&t&W&A&B&K&P&X&C&Y&M&R).
 exists k,p,i,l,t. refine (conj W (conj A (conj B (conj K (conj P
   (conj X (conj C (conj Y (conj _ R))))))))).
 destruct M as [M|M];[left|right;exact M]. split;[exact M|].
 pose proof (proj1 K) as T. pose proof (proj1 P) as F.
 destruct (PipelineWriteKilled.forced _ _ _ _ k t q L N ltac:(lia) Q X C R M) as [u [J [E|E]]].
 - exists u. exact (conj J E).
 - rewrite (PipelineWriteSteady.supply _ _ _ _ i k u q L (proj1 W) A K ltac:(lia)) in E.
   discriminate E.
Qed.
Definition clear (s:nat->IFF) p n := forall j q,p=S(S j) -> 0<=q<64 -> NpcDeepLdAg.sent (fst(s p)) q=true ->
 LdOwnerRead.index (fst(s p)) q=Z.of_nat n -> NpcDeepLdKeep.state (fst(s p)) q=9 ->
 ~crossed s q (S j).
Lemma sufficient init env s h p n:DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h ->
 (p<=h)%nat -> clear s p n -> PipelineLoadPending.clear s p n.
Proof.
 intros L N T C j q J Q V I B X. apply (C _ _ J Q V I B).
 exact (reduce _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia))
   ltac:(intros u b P;apply N;lia) Q X).
Qed.
Theorem compare init env s h p a n m x y :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (p<h)%nat -> a<>0 ->
 StateNextProducer.issued (fst(s p)) n a x -> StateNextProducer.issued (fst(s p)) m a y ->
 n=m /\ (x=y \/ exists j q,p=S(S j) /\ 0<=q<64 /\ NpcDeepLdAg.sent (fst(s p)) q=true /\
   LdOwnerRead.index (fst(s p)) q=Z.of_nat n /\ state (fst(s p)) q=9 /\ crossed s q (S j)).
Proof.
 intros L N T A X Y.
 destruct (PipelineLoadPending.compare _ _ _ _ L N p a n m x y T A X Y) as [D [E|(j&q&J&Q&V&I&B&C)]].
 - exact (conj D (or_introl E)).
 - split;[exact D|]. right. exists j,q. refine (conj J (conj Q (conj V (conj I (conj B _))))).
   exact (reduce _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia)) ltac:(intros u b P;apply N;lia) Q C).
Qed.
End PipelineWriteInterleave.
