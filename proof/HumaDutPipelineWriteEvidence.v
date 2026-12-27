From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

Import Bus.

From Huma Require Import HumaDutNpcDeepLdIqLsuPort.
From Huma Require Import HumaDutPipelineWriteIndex HumaDutPipelineWriteDuplicate.

From Huma Require Import HumaDutPipelineWriteLaunch.
From Huma Require Import HumaDutPipelineWriteDcl HumaDutPipelineWriteConflict HumaDutNpcDeepLdIqLsuPairs
 HumaDutStqFastTypeQPlain HumaDutStateNextProducer HumaDutCsrPathIqLoadResult HumaDutNpcDeepLdAg HumaDutLdOwnerRead HumaDutNpcDeepLdKeep.
Module PipelineWriteEvidence.
Import PipelineWriteLaunch PipelineWriteDcl PipelineWriteDuplicate NpcDeepLdIqLsuPairs.
Definition source st q i:=wbd st q i \/ returned st q i.
Lemma read init env s j i q :
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 direct (fst(s(S j))) i -> word (fst(s(S j))) (NpcDeepLdIqLsuPort.bank_id i)=q ->
 source (fst(s j)) q i.
Proof.
 intros L I A E. destruct (launch _ _ _ _ _ _ L I A E) as [W|D];[now left|].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [x H].
 right. exact (decoded _ _ _ _ H I D).
Qed.
Definition pair st q:=exists i l,(14<=i<18 /\ 14<=l<18 /\ i<>l)%nat /\
 source st q i /\ source st q l.
Lemma previous init env s j q :
 DutTrace.legal init env s (S j) -> PipelineWriteConflict.duplicate (fst(s(S j))) q -> pair (fst(s j)) q.
Proof.
 intros L D. destruct (sources _ _ D) as (i&l&[I [U T]]&V&W&E&F).
 exists i,l. split;[auto|]. exact (conj (read _ _ _ _ _ _ L I V E) (read _ _ _ _ _ _ L U W F)).
Qed.
Lemma location st i : (14<=i<18)%nat -> address st i=word st (PipelineWriteIndex.index i).
Proof.
 intro I. assert (A:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
 destruct A as [->|[->|[->| ->]]];reflexivity.
Qed.
Definition repeated st q:=exists i, (14<=i<18)%nat /\ wbd st q i /\ duplicate st i.
Definition mixed st q:=exists i l,(14<=i<18 /\ 14<=l<18 /\ i<>l)%nat /\ wbd st q i /\ returned st q l.
Definition replies st q:=exists i l,(14<=i<18 /\ 14<=l<18 /\ i<>l)%nat /\ returned st q i /\ returned st q l.
Lemma classify d st q: observed d st -> pair st q ->
 repeated st q \/ mixed st q \/ replies st q.
Proof.
 intros H (i&l&[I [U T]]&[V|V]&[W|W]).
 - left. exists i. split;[exact I|]. split;[exact V|]. exists l. split;[exact U|]. split;[congruence|].
   split;[exact (active d st l H U (proj1 W))|].
   rewrite (location _ _ I),(location _ _ U),(proj1 (proj2 W)),(proj1 (proj2 V)). reflexivity.
 - right;left. exists i,l. auto.
 - right;left. exists l,i. split;[lia|auto].
 - right;right. exists i,l. auto.
Qed.
Theorem compare init env s j a n m x y :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> a<>0 ->
 StateNextProducer.issued (fst(s j)) n a x -> StateNextProducer.issued (fst(s j)) m a y ->
 n=m /\ (x=y \/ exists p q,j=S p /\ 0<=q<64 /\ NpcDeepLdAg.sent (fst(s j)) q=true /\
   LdOwnerRead.index (fst(s j)) q=Z.of_nat n /\ NpcDeepLdKeep.state (fst(s j)) q=9 /\
   (repeated (fst(s p)) q \/ mixed (fst(s p)) q \/ replies (fst(s p)) q)).
Proof.
 intros L N A X Y.
 destruct (PipelineWriteConflict.compare _ _ _ _ _ _ _ _ _ L N A X Y) as [-> [Z|Z]];split;try reflexivity;[now left|].
 destruct Z as (q&Q&V&D&M&K).
 destruct j as [|p].
 { destruct X as [X|X],Y as [Y|Y].
   - left. exact (PipelineWriteConflict.arithmetic _ _ _ _ _ _ _ _ _ L N X Y).
   - contradiction (PipelineWriteConflict.distinct _ _ _ _ _ _ _ _ _ L N X Y).
   - contradiction (PipelineWriteConflict.distinct _ _ _ _ _ _ _ _ _ L N Y X).
   - pose proof (proj1 (CsrPathIqLoadResult.selected _ _ _ _ O _ _ _ L N ltac:(lia) X)). lia. }
 right. exists p,q. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ P)) as [d H].
 exact (conj eq_refl (conj Q (conj V (conj D (conj M (classify _ _ _ H (previous _ _ _ _ _ P K))))))).
Qed.
End PipelineWriteEvidence.
