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

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutWbRobRetained.
From Huma Require Import HumaDutPipelineWriteStampPair.
Import PipelineWriteStampPair.

From Huma Require Import HumaDutPipelineEpochInterval HumaDutPipelineEpochCount.
Import PipelineEpochCount.

From Huma Require Import HumaDutPipelineEpochGap.
From Huma Require Import HumaDutPipelineEpochWrap.

From Huma Require Import HumaDutPipelineEpochFive HumaDutPipelineEpochNonempty
 HumaDutPipelineWriteStampSource.
Import PipelineWriteStampSource.

Import PipelineEpochWrap.

From Huma Require Import HumaDutPipelineEpochThird HumaDutPipelineEpochForty
 HumaDutPipelineEpochCost HumaDutPipelineEpochBank.
Import PipelineEpochThird.

From Huma Require Import HumaDutPipelineEpochStart.
Import PipelineEpochStart.
Module PipelineEpochBudget.
Lemma silent s q k t:(k<=t)%nat -> quiet s q k t -> count s q k t=0.
Proof.
 induction t as [|t IH];intros T W.
 - replace k with O by lia. reflexivity.
 - destruct (Nat.eq_dec k (S t)) as [->|D];[unfold count;lia|].
   specialize (IH ltac:(lia) ltac:(intros b B;apply W;lia)).
   destruct (W t ltac:(lia)) as [A Y]. unfold count in *. cbn [total]. unfold pulse.
   rewrite A,Y. cbn [Z.b2z]. lia.
Qed.
Lemma bound init env s h q t r m :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> 0<=q<64 ->
 (0<t<r /\ r<=h)%nat -> (forall u,(t<=u<r)%nat -> MatchDecodeBus.powered (env u)=true) ->
 1<=m -> count s q t r=16*m -> 40*m<=Z.of_nat (r-t)+2.
Proof.
 intros L N Q T P M E. destruct (Z_le_gt_dec (40*m) (Z.of_nat (r-t)+2)) as [D|D];[assumption|].
 assert (U:(S(S t)<r)%nat) by (pose proof (range s q t r ltac:(lia));lia).
 pose proof (PipelineEpochGap.spacing _ _ _ t q (WbRobRetained.prefix _ _ _ _ (S(S t)) L ltac:(lia))
    ltac:(intros a b W;apply N;lia) ltac:(lia) Q (P t ltac:(lia)) (P (S t) ltac:(lia))) as A.
 assert (H:PipelineEpochFive.held s q (S(S t)) r).
 { intros x T0 V. exact (PipelineEpochNonempty.safe _ _ _ _ _
     (WbRobRetained.prefix _ _ _ _ (S(S(S x))) L ltac:(lia)) ltac:(intros a b W;apply N;lia)
     ltac:(lia) Q (P x ltac:(lia)) (P (S x) ltac:(lia)) V). }
 pose proof (PipelineEpochFive.capacity _ _ _ _ _ L N Q (Z.to_nat (8*m-1)) (S(S t)) r
    ltac:(lia) ltac:(intros;apply P;lia) H) as C.
 unfold count in *. cbn [total] in C. lia.
Qed.
Definition charge s q k r i:=exists m,1<=m /\ count s q k r=16*m /\
 40*m+3<=Z.of_nat (r-k) /\ PipelineEpochCost.toll s i k (Nat.pred r) (13*Z.to_nat m+1)%nat.
Theorem cost init env s j q k r i l :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 ordered env s q j k r i l -> tracked s q j i k ->
 exists t,(k<=t<r)%nat /\ quiet s q k t /\
 (past env s q i k t \/ (stalled env s q k t /\ charge s q k r i)).
Proof.
 intros L N Q O Tr.
 destruct (first _ _ _ _ _ _ _ _ _ L N Q O Tr) as (t&T&W&[Y|Y]).
 - exists t. auto.
 - exists t. split;[exact T|]. split;[exact W|]. right. split;[exact Y|].
   destruct (PipelineEpochForty.interval _ _ _ _ _ _ _ _ _ L N Q O) as (m&M&E&B).
   destruct O as ([I [J [D [K R]]]]&X&_&Src&_).
   assert (Power:forall u,(t<=u<r)%nat -> MatchDecodeBus.powered (env u)=true).
   { intros u U;exact (PipelineEpochInterval.powered _ _ _ _ _ _ _ u L I X (proj1 Src) ltac:(lia)). }
   pose proof (silent s q k t ltac:(lia) W) as Z.
   pose proof (bound _ _ _ _ q t r m L N Q ltac:(lia) Power M ltac:(unfold count in *;lia)) as A.
   destruct Y as (u&U&_&_&_&_&F).
   exists m. split;[exact M|]. split;[exact E|]. split;[lia|].
   pose proof (PipelineEpochBank.period _ _ _ _ _ _ _ L I Tr X (proj1 Src)) as G.
   destruct (PipelineEpochCost.count _ _ _ _ (13*Z.to_nat m+1)%nat G ltac:(lia)) as (xs&P&T0&A0).
   exists xs. split;[exact P|]. split;[exact T0|].
   intros y C. destruct (A0 y C) as [T1 E0]. split;[lia|exact E0].
Qed.
End PipelineEpochBudget.
