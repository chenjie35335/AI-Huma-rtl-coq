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
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutPipelineWriteDcl.

From Huma Require Import HumaDutPipelineWritePort HumaDutNpcDeepLdIqLsuPairs.
Import NpcDeepLdIqLsuPairs PipelineWritePort.

From Huma Require Import HumaDutPipelineWriteCause HumaDutPipelineWriteWinner HumaDutPipelineWriteEvidence HumaDutNpcDeepLdWindow
 HumaDutStqFastTypeQPlain HumaDutStateNextProducer HumaDutNpcDeepLdAg HumaDutLdOwnerRead HumaDutNpcDeepLdKeep.
Module PipelineWriteCollision.
Import PipelineWriteCause PipelineWriteEvidence PipelineWriteDcl.
Definition multi st q:=exists i,(14<=i<18)%nat /\ valid st i=true /\ address st i=q /\ duplicate st i.
Definition replayed st aft q:=exists i l,(14<=i<18 /\ 14<=l<18 /\ i<>l)%nat /\
 returned aft q i /\ returned aft q l /\ retry st i q.
Lemma both init env s j q:
 DutTrace.legal init env s (S j) -> replies (fst(s(S j))) q ->
 multi (fst(s(S j))) q \/ replayed (fst(s j)) (fst(s(S j))) q.
Proof.
 intros L (i&l&[I [U N]]&A&B).
 destruct (origin _ _ _ _ i q L I (proj2 (PipelineWritePort.previous _ _ _ _ _ _ L I A))) as [[F X]|P].
 - destruct (origin _ _ _ _ l q L U (proj2 (PipelineWritePort.previous _ _ _ _ _ _ L U B))) as [[G Y]|R].
   + left. exists i. split;[exact I|]. split;[exact F|]. split;[exact X|].
     exists l. split;[exact U|]. split;[congruence|]. exact (conj G (eq_trans Y (eq_sym X))).
   + right. exists l,i. split;[lia|]. exact (conj B (conj A R)).
 - right. exists i,l. split;[lia|]. exact (conj A (conj B P)).
Qed.
Lemma prior d st q:observed d st -> repeated st q -> multi st q.
Proof.
 intros H (i&I&[S [Q _]]&D). exists i.
 exact (conj I (conj (active _ _ _ H I S) (conj (eq_trans (location _ _ I) Q) D))).
Qed.
Theorem compare init env s j a n m x y :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> a<>0 ->
 StateNextProducer.issued (fst(s j)) n a x -> StateNextProducer.issued (fst(s j)) m a y ->
 n=m /\ (x=y \/ exists t q,j=S(S t) /\ 0<=q<64 /\ NpcDeepLdAg.sent (fst(s j)) q=true /\
   LdOwnerRead.index (fst(s j)) q=Z.of_nat n /\ NpcDeepLdKeep.state (fst(s j)) q=9 /\
   (multi (fst(s(S t))) q \/ replayed (fst(s t)) (fst(s(S t))) q)).
Proof.
 intros L N A X Y.
 destruct (PipelineWriteEvidence.compare _ _ _ _ _ _ _ _ _ L N A X Y) as [D [E|(p&q&J&Q&V&T&W&K)]].
 - exact (conj D (or_introl E)).
 - subst j. pose proof (DutEdge.previous _ _ _ _ L) as M.
   destruct (NpcDeepLdWindow.powered _ _ _ _ _ M Q (proj1 (andb_prop _ _ V))) as [U _].
   destruct p as [|t];[lia|]. split;[exact D|]. right. exists t,q.
   split;[reflexivity|]. split;[exact Q|]. split;[exact V|]. split;[exact T|]. split;[exact W|].
   pose proof (DutEdge.previous _ _ _ _ M) as B. destruct (Frame.at_edge _ _ _ _ B) as [d H].
   destruct K as [K|[K|K]].
   + left;exact (prior _ _ _ H K).
   + left;exact (prior _ _ _ H (PipelineWriteWinner.repeat_mixed _ _ _ _ _ B Q K)).
   + exact (both _ _ _ _ _ B K).
Qed.
End PipelineWriteCollision.
