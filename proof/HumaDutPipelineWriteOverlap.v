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
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutPipelineWriteDcl.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutStateNextProducer HumaDutNpcDeepLdAg
 HumaDutLdOwnerRead HumaDutNpcDeepLdKeep.
From Huma Require Import HumaDutPipelineWriteHistory HumaDutPipelineWriteCollision.
Module PipelineWriteOverlap.
Import PipelineWriteHistory PipelineWriteCollision.
Definition pending (s:nat->IFF) q j:=exists k p i l,
 (14<=i<18 /\ 14<=l<18 /\ i<>l /\ k<p)%nat /\
 PipelineWriteDcl.returned (fst(s j)) q i /\ PipelineWriteDcl.returned (fst(s j)) q l /\
 trail s i q k j /\ trail s l q p j.
Definition simultaneous (s:nat->IFF) q j:=exists t,(0<t<=j)%nat /\ multi (fst(s t)) q.
Lemma hidden init env s j q:DutTrace.legal init env s (S j) ->
 replayed (fst(s j)) (fst(s(S j))) q ->
 simultaneous s q (S j) \/ pending s q (S j).
Proof.
 intros L (i&l&[I [U N]]&A&B&_).
 destruct (origin _ _ _ _ _ _ L I ltac:(lia) A) as [k K].
 destruct (origin _ _ _ _ _ _ L U ltac:(lia) B) as [p P].
 destruct (Nat.lt_trichotomy k p) as [T|[T|T]].
 - right. exists k,p,i,l. split;[lia|]. exact (conj A (conj B (conj K P))).
 - subst p. destruct K as [J [[_ [V X]] _]],P as [_ [[_ [W Y]] _]].
   left. exists k. split;[lia|]. exists i. split;[exact I|]. split;[exact V|]. split;[exact X|].
   exists l. split;[exact U|]. split;[congruence|]. exact (conj W (eq_trans Y (eq_sym X))).
 - right. exists p,k,l,i. split;[lia|]. exact (conj B (conj A (conj P K))).
Qed.
Theorem compare init env s j a n m x y :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> a<>0 ->
 StateNextProducer.issued (fst(s j)) n a x -> StateNextProducer.issued (fst(s j)) m a y ->
 n=m /\ (x=y \/ exists t q,j=S(S t) /\ 0<=q<64 /\ NpcDeepLdAg.sent (fst(s j)) q=true /\
   LdOwnerRead.index (fst(s j)) q=Z.of_nat n /\ NpcDeepLdKeep.state (fst(s j)) q=9 /\
   (simultaneous s q (S t) \/ pending s q (S t))).
Proof.
 intros L N A X Y.
 destruct (PipelineWriteCollision.compare _ _ _ _ _ _ _ _ _ L N A X Y) as [D [E|(t&q&J&Q&V&T&W&K)]].
 - exact (conj D (or_introl E)).
 - subst j. split;[exact D|]. right. exists t,q. split;[reflexivity|].
   split;[exact Q|]. split;[exact V|]. split;[exact T|]. split;[exact W|].
   destruct K as [B|B].
   + left. exists (S t). split;[lia|exact B].
   + exact (hidden _ _ _ _ _ (DutEdge.previous _ _ _ _ (DutEdge.previous _ _ _ _ L)) B).
Qed.
End PipelineWriteOverlap.
