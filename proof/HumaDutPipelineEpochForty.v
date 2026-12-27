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

From Huma Require Import HumaDutPipelineWriteFault.

From Huma Require Import HumaDutPipelineWriteCurrent HumaDutPipelineWriteResource
 HumaDutPipelineWriteBurstTrace HumaDutPipelineWriteEpisode HumaDutStqFastTypeQPlain
 HumaDutWbRobRetained HumaDutStateNextProducer.
From Huma Require Import HumaDutPipelineWriteStampPair.
Import PipelineWriteStampPair.

From Huma Require Import HumaDutPipelineEpochCount.
Import PipelineEpochCount.

From Huma Require Import HumaDutPipelineEpochWrap HumaDutPipelineEpochBank.
Import PipelineEpochWrap PipelineEpochBank PipelineWriteResource PipelineWriteCurrent.
From Huma Require Import HumaDutPipelineEpochFive HumaDutPipelineEpochCost HumaDutPipelineEpochNonempty
 HumaDutPipelineEpochInterval.
Module PipelineEpochForty.
Import PipelineEpochCost.
Lemma interval init env s j q k r i l :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 PipelineWriteStampPair.ordered env s q j k r i l ->
 exists m,1<=m /\ PipelineEpochCount.count s q k r=16*m /\ 40*m<=Z.of_nat (r-k).
Proof.
 intros L N Q O. destruct (PipelineEpochFive.alternative _ _ _ _ _ _ _ _ _ L N Q O) as (m&M&E&[D|(t&T&V&A)]).
 - exists m;auto.
 - destruct O as ([I [_ [_ [K J]]]]&X&Y&[B _]&_).
   pose proof (PipelineEpochNonempty.safe _ _ _ t q (WbRobRetained.prefix _ _ _ _ (S(S(S t))) L ltac:(lia))
     ltac:(intros a b W;apply N;lia) ltac:(lia) Q
     (PipelineEpochInterval.powered _ _ _ _ _ _ _ t L I X B ltac:(lia))
     (PipelineEpochInterval.powered _ _ _ _ _ _ _ (S t) L I X B ltac:(lia)) V). congruence.
Qed.
Definition cost s q i k r:=exists m,1<=m /\ PipelineEpochCount.count s q k r=16*m /\
 40*m<=Z.of_nat (r-k) /\ toll s i k (Nat.pred r) (13*Z.to_nat m)%nat.
Definition limited env s q j:=exists k r i l,
 PipelineWriteStampPair.ordered env s q j k r i l /\ laps s q j k r /\
 burden s i k j /\ burden s l r j /\ cost s q i k r.
Lemma strengthen init env s q j :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 conflict env s q j -> limited env s q j.
Proof.
 intros L N Q (k&r&i&l&O&E&A&C&_).
 exists k,r,i,l. refine (conj O (conj E (conj A (conj C _)))).
 destruct (interval _ _ _ _ _ _ _ _ _ L N Q O) as (m&R&Z&W).
 pose proof (proj2 (proj2 (proj2 (proj2 (proj1 O))))) as J.
 exists m. split;[exact R|]. split;[exact Z|]. split;[exact W|].
 destruct (PipelineEpochCost.count _ _ _ _ (13*Z.to_nat m)%nat A ltac:(lia)) as (xs&P&T&A0).
 exists xs. split;[exact P|]. split;[exact T|].
 intros t M. destruct (A0 t M) as [T0 E0]. split;[lia|exact E0].
Qed.
Import StateNextProducer PipelineWriteFault PipelineWriteBurstTrace PipelineWriteEpisode.
Theorem classify init env s h p a n m x y :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (p<h)%nat -> a<>0 ->
 issued (fst(s p)) n a x -> issued (fst(s p)) m a y ->
 n=m /\ (x=y \/ exists j q,p=S(S j) /\ collision s p n a x y q /\
 exposure env s q (S j) /\ burst env s q (S j) /\ episode env s q (S j) /\
 (mismatch s p n a x y \/ all_live (fst(s(S j))) q /\ limited env s q j)).
Proof.
 intros L N T A X Y.
 destruct (PipelineEpochCost.classify _ _ _ _ _ _ _ _ _ _ L N T A X Y) as [D [E|(j&q&J&F&O&W&R&U)]].
 - exact (conj D (or_introl E)).
 - split;[exact D|]. right. exists j,q. refine (conj J (conj F (conj O (conj W (conj R _))))).
   destruct U as [U|U];[left;assumption|right]. split;[exact (proj1 U)|].
   exact (strengthen _ _ _ _ j (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia))
     ltac:(intros b c H;apply N;lia) (proj1 (proj2 (proj2 (proj2 (proj2 F))))) (proj2 U)).
Qed.
End PipelineEpochForty.
