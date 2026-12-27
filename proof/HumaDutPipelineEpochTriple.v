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

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutWbRobRetained.
From Huma Require Import HumaDutPipelineWriteStampPair.
Import PipelineWriteStampPair.

From Huma Require Import HumaDutPipelineEpochInterval HumaDutPipelineEpochCount.
Import PipelineEpochCount.

From Huma Require Import HumaDutPipelineEpochWrap.
From Huma Require Import HumaDutPipelineWriteDc HumaDutPipelineWriteContest.

From Huma Require Import HumaDutPipelineEpochReply.

From Huma Require Import HumaDutPipelineEpochFive HumaDutPipelineEpochNonempty
 HumaDutPipelineWriteStampSource.
Import PipelineWriteStampSource PipelineEpochReply.
From Huma Require Import HumaDutPipelineWriteRsMux.

From Huma Require Import HumaDutPipelineEpochConcurrent.
Import PipelineEpochConcurrent PipelineEpochWrap.

From Huma Require Import HumaDutPipelineEpochThird HumaDutPipelineEpochForty.
Module PipelineEpochTriple.
Import PipelineEpochThird.
Definition three env s q i l k r b:=exists p u,
 (14<=p<18 /\ p<>i /\ p<>l /\ 1<u<r)%nat /\ PipelineWriteRsMux.response (fst(s b)) q p /\
 normal env s q p u b /\ age s q u=age s q k /\ lap40 s q u r /\
 (((u<k)%nat /\ lap40 s q u k) \/ ((k<u)%nat /\ lap40 s q k u)).
Theorem distinct init env s j q k r i l b :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 PipelineWriteStampPair.ordered env s q j k r i l ->
 tracked s q j i k -> tracked s q j l r -> (r<=b<S j)%nat ->
 quiet s q r b -> PipelineWriteDc.returned (fst(s b)) q=true ->
 three env s q i l k r b.
Proof.
 intros L N Q ([I [J [D [K R]]]]&X&_&[B [C _]]&A&_&E) Tr Tr2 T W H.
 destruct (earlier _ _ _ _ _ _ _ _ L N Q J A Tr2 T W H)
   as (p&u&[P [Ne U]]&V&Z&M&F).
 assert (Y:p<>i).
 { intros G;subst p. destruct b as [|b];[lia|].
   pose proof (PipelineEpochConcurrent.busy init env s j q k i b L Q I Tr ltac:(lia) V) as Y.
   destruct (Nat.eq_dec r (S b)) as [G|G].
   - subst r. apply D. exact (PipelineWriteContest.one _ _ _ _ L N i l q (S b) ltac:(lia)
      (conj (proj1 (proj1 (proj2 A))) (conj (proj1 (proj2 (proj1 (proj2 A)))) Y)) (proj1 (proj2 A))).
   - pose proof (triggered _ _ _ _ q i (WbRobRetained.prefix _ _ _ _ (S b) L ltac:(lia)) Q I Y) as Z0.
     rewrite (proj2 (W b ltac:(lia))) in Z0. discriminate. }
 assert (M0:age s q u=age s q k) by (rewrite M;exact (eq_sym E)).
 exists p,u. split;[lia|]. split;[exact V|]. split;[exact Z|]. split;[exact M0|]. split;[exact F|].
 pose proof Z as (_&_&C0&_&_&Power).
 pose proof (sent _ _ _ _ q u p L Q ltac:(lia) C0) as G0.
 pose proof (sent _ _ _ _ q k i L Q ltac:(lia) C) as G.
 destruct (Nat.lt_ge_cases u k) as [Z0|Z0].
 - left. split;[lia|]. exact (gap _ _ _ _ q u k L N Q ltac:(lia)
    ltac:(intros;apply Power;lia) M0 G0 G).
 - destruct (Nat.eq_dec u k) as [->|Z1].
   + exfalso;apply Y. exact (PipelineWriteContest.one _ _ _ _ L N p i q k ltac:(lia) C0 C).
   + right. split;[lia|].
     refine (gap _ _ _ _ q k u L N Q ltac:(lia) _ (eq_sym M0) G G0).
     intros t D0. exact (PipelineEpochInterval.powered _ _ _ _ _ _ _ t L I X B ltac:(lia)).
Qed.
Theorem single init env s j q k r i l b :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 PipelineWriteStampPair.ordered env s q j k r i l ->
 tracked s q j i k -> tracked s q j l r -> (r<=b<S j)%nat ->
 quiet s q r b -> PipelineWriteDc.returned (fst(s b)) q=true ->
 (82<=r)%nat.
Proof.
 intros L N Q O Tr Tr2 T W E.
 destruct (distinct _ _ _ _ _ _ _ _ _ _ L N Q O Tr Tr2 T W E) as
   (p&u&V&_&_&_&(m&M&G&D)&[[J (n&Y&X&Z)]|[J (n&Y&X&Z)]]).
 - pose proof (PipelineEpochForty.interval _ _ _ _ _ _ _ _ _ L N Q O) as (w&H&_&R). lia.
 - pose proof (proj1 O). lia.
Qed.
Lemma tail init env s j q k r i l :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 PipelineWriteStampPair.ordered env s q j k r i l -> (S j-r<40)%nat -> quiet s q r (S j).
Proof.
 intros L N Q O A. destruct (proj2 (elapsed _ _ _ _ _ _ _ _ _ L N Q O)) as [Z|(m&M&C&_)].
 - exact Z.
 - destruct O as ([I [J [_ [K R]]]]&_&X&_&[B [D _]]&_).
   pose proof (sent _ _ _ _ q r l L Q ltac:(lia) D) as F.
   destruct r as [|r];[lia|].
   assert (H:40*m<=Z.of_nat (S j-S r)).
   { refine (PipelineEpochFive.distance _ _ _ _ _ L N Q r (S j) m ltac:(lia) _ _ F M C).
     - intros t T. exact (PipelineEpochInterval.powered _ _ _ _ _ _ _ t L J X B ltac:(lia)).
     - intros t T V. exact (PipelineEpochNonempty.safe _ _ _ _ _
         (WbRobRetained.prefix _ _ _ _ (S(S(S t))) L ltac:(lia)) ltac:(intros x y W;apply N;lia)
         ltac:(lia) Q (PipelineEpochInterval.powered _ _ _ _ _ _ _ t L J X B ltac:(lia))
         (PipelineEpochInterval.powered _ _ _ _ _ _ _ (S t) L J X B ltac:(lia)) V). }
   lia.
Qed.
Theorem exclude init env s j q k r i l b :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 PipelineWriteStampPair.ordered env s q j k r i l ->
 tracked s q j i k -> tracked s q j l r -> (r<=b<S j /\ S j<82)%nat ->
 PipelineWriteDc.returned (fst(s b)) q=false.
Proof.
 intros L N Q O Tr Tr2 T.
 destruct (PipelineWriteDc.returned _ _) eqn:E;[|reflexivity].
 destruct (PipelineEpochForty.interval _ _ _ _ _ _ _ _ _ L N Q O) as (m&M&_&D).
 pose proof (proj1 O). pose proof (tail _ _ _ _ _ _ _ _ _ L N Q O ltac:(lia)) as W.
 pose proof (single _ _ _ _ _ _ _ _ _ b L N Q O Tr Tr2 ltac:(lia) ltac:(unfold quiet;intros;apply W;lia) E). lia.
Qed.
End PipelineEpochTriple.
