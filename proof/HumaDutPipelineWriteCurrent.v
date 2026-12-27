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

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutNpcDeepLdKeep.

From Huma Require Import HumaDutStateNextProducer.

From Huma Require Import HumaDutPipelineWriteResource.
From Huma Require Import HumaDutPipelineWriteFault.

From Huma Require Import HumaDutPipelineWriteBurstTrace.

From Huma Require Import HumaDutPipelineWriteDcl HumaDutPipelineWriteParkHit
 HumaDutPipelineWriteEpisode.
Module PipelineWriteCurrent.
Import PipelineWriteResource StateNextProducer PipelineWriteFault PipelineWriteBurstTrace PipelineWriteEpisode.
Definition all_live st q:=forall i,(14<=i<18)%nat -> PipelineWriteDcl.returned st q i ->
 current st q i=true.
Lemma uniform init env s j q:DutTrace.legal init env s (S j) -> 0<=q<64 ->
 NpcDeepLdKeep.state (fst(s(S j))) q=9 ->
 (forall i l,pair (fst(s j)) q i l -> current (fst(s j)) q i=current (fst(s j)) q l) ->
 all_live (fst(s j)) q.
Proof.
 intros L Q V P i I A.
 pose proof (proj2 (proj2 (proj2 (proj2 A)))) as B.
 destruct (PipelineWriteParkHit.current _ _ _ _ _ L Q V B) as (l&J&C&X).
 destruct (Nat.eq_dec i l) as [->|D];[exact X|].
 exact (eq_trans (P i l (conj (conj I (conj J D)) (conj A C))) X).
Qed.
Theorem classify init env s h p a n m x y :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (p<h)%nat -> a<>0 ->
 issued (fst(s p)) n a x -> issued (fst(s p)) m a y ->
 n=m /\ (x=y \/ exists j q,p=S(S j) /\ collision s p n a x y q /\
 exposure env s q (S j) /\ burst env s q (S j) /\ episode env s q (S j) /\
 (mismatch s p n a x y \/ all_live (fst(s(S j))) q)).
Proof.
 intros L N T A X Y.
 destruct (PipelineWriteEpisode.classify _ _ _ _ _ _ _ _ _ _ L N T A X Y) as [D [E|(j&q&J&F&O&W&R&U)]].
 - exact (conj D (or_introl E)).
 - split;[exact D|]. right. exists j,q. refine (conj J (conj F (conj O (conj W (conj R _))))).
   destruct U as [U|U];[left;assumption|right]. subst p.
   destruct F as (_&_&_&_&Q&_&_&V).
   exact (uniform _ _ _ _ q (WbRobRetained.prefix _ _ _ _ (S(S j)) L ltac:(lia)) Q V U).
Qed.
End PipelineWriteCurrent.
