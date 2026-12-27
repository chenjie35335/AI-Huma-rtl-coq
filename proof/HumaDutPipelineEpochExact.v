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

From Huma Require Import HumaDutPipelineWriteStall.
From Huma Require Import HumaDutPipelineEpochLimit HumaDutPipelineEpochForty
 HumaDutPipelineWriteCurrent HumaDutPipelineWriteResource HumaDutWbRobRetained
 HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutPipelineStoreEpoch HumaDutPipelineWriteFault
 HumaDutStateNextProducer.
Module PipelineEpochExact.
Import PipelineWriteFault PipelineStoreEpoch StateNextProducer.
Lemma old_enough env s q i k r :
 PipelineEpochLimit.bounds env s q i k r -> (1<k<r)%nat ->
 (43<=r /\ (r-k=40 -> 82<=r))%nat.
Proof.
 intros (m&M&_&W&_&[A|(u&p&z&U&(_&[T _]&_)&Z&_&Y)]) K;lia.
Qed.
Lemma history_time env s q j:history env s q j -> (42<=j)%nat.
Proof.
 intros (k&r&i&l&([_ [_ [_ [K J]]]]&_)&B&_).
 pose proof (old_enough _ _ _ _ _ _ B K). lia.
Qed.
Theorem compare init env s h p a n m x y :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (p<h)%nat -> a<>0 ->
 issued (fst(s p)) n a x -> issued (fst(s p)) m a y ->
 n=m /\ (x=y \/ mismatch s p n a x y \/
 (44<=p)%nat /\ exists j q,p=S(S j) /\ collision s p n a x y q /\
 PipelineWriteResource.exposure env s q (S j) /\ PipelineWriteStall.schedule env s q (S j) /\
 PipelineWriteCurrent.all_live (fst(s(S j))) q /\ history env s q j).
Proof.
 intros L N T A X Y.
 destruct (PipelineEpochForty.classify _ _ _ _ _ _ _ _ _ _ L N T A X Y) as [D [E|(j&q&J&F&O&W&R&U)]].
 - exact (conj D (or_introl E)).
 - split;[exact D|]. right. destruct U as [U|[U _]];[auto|right].
   pose proof (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia)) as P.
   assert (NA:StqFastTypeQPlain.no_atomic s (S j)) by (intros b c H;apply N;lia).
   pose proof F as (_&_&_&_&Q&_).
   pose proof (PipelineWriteStall.history _ _ _ _ _ P NA Q (PipelineWriteFault.trace _ _ _ _ _ P NA Q O)) as S0.
   assert (H:history env s q j).
   { destruct O as (k0&r0&i0&l0&t&u&_&_&_&_&_&_&_&_&_&B).
     exact (from_banks _ _ _ _ _ P NA Q B U). }
   split;[pose proof (history_time _ _ _ _ H);lia|]. exists j,q. exact (conj J (conj F (conj O (conj S0 (conj U H))))).
Qed.
End PipelineEpochExact.
