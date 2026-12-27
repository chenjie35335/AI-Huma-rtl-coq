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

From Huma Require Import HumaDutPipelineEpochCount.
Import PipelineEpochCount.

From Huma Require Import HumaDutPipelineEpochFive HumaDutPipelineEpochNonempty
 HumaDutPipelineEpochInterval.
From Huma Require Import HumaDutPipelineEpochDelay HumaDutPipelineEpochLaunch
 HumaDutPipelineEpochForty HumaDutPipelineEpochRate HumaDutPipelineEpochPrior
 HumaDutPipelineWriteStampSource HumaDutPipelineWriteDc HumaDutPipelineEpochStep
 HumaDutMatchDecodeBus HumaDutLdOwnerUpdate.
Module PipelineEpochLimit.
Import PipelineEpochFive.
Lemma start init env s h q a b m:
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> 0<=q<64 ->
 (0<a<b /\ b<=h)%nat -> (forall t,(a<=t<b)%nat -> MatchDecodeBus.powered (env t)=true) ->
 PipelineEpochStep.launch (fst(s a)) q=true ->
 1<=m -> count s q (S a) b=16*m -> Z.of_nat (b-S a)=40*m ->
 PipelineWriteDc.returned (fst(s(S a))) q=true.
Proof.
 intros L N Q T P F M C D.
 destruct (PipelineWriteDc.returned _ _) eqn:E;[reflexivity|].
 assert (R:forall t,(a<=t /\ S t<b)%nat -> pulse (fst(s t)) q + pulse (fst(s(S t))) q<=1)
   by (intros t Y;exact (side _ _ _ _ _ L N Q t ltac:(lia) (P t ltac:(lia)) (P (S t) ltac:(lia)))).
 pose proof (PipelineEpochDelay.quiet _ _ _ a q
   (WbRobRetained.prefix _ _ _ _ (S(S(S(S a)))) L ltac:(lia))
   ltac:(intros x y W;apply N;lia) ltac:(lia) Q (P a ltac:(lia)) (P (S a) ltac:(lia))
   (P (S(S a)) ltac:(lia)) F E) as Z.
 assert (A:held s q a b).
 { intros t Y. exact (PipelineEpochNonempty.safe _ _ _ t q
    (WbRobRetained.prefix _ _ _ _ (S(S(S t))) L ltac:(lia))
    ltac:(intros x y W;apply N;lia) ltac:(lia) Q (P t ltac:(lia)) (P (S t) ltac:(lia))). }
 assert (J:1<=pulse (fst(s a)) q) by (unfold pulse;rewrite F;destruct (LdOwnerUpdate.allocated _ _);cbn;lia).
 pose proof (R a ltac:(lia)) as R0. pose proof (R (S a) ltac:(lia)) as R1.
 assert (B:pulse (fst(s(S(S a)))) q=0).
 { pose proof (limits (fst(s(S(S a)))) q).
   destruct (Z.eq_dec (pulse (fst(s(S(S a)))) q) 0) as [Y|Y];[exact Y|].
   destruct (pair _ _ _ _ _ L N Q a ltac:(lia) (P a ltac:(lia)) (P (S a) ltac:(lia))
      (A a ltac:(lia)) J ltac:(lia)) as [U _].
   unfold pulse at 1 in R0. rewrite F,U in R0. pose proof (limits (fst(s(S a))) q). cbn [Z.b2z] in R0. lia. }
 destruct b as [|[|b]];try lia.
 pose proof (R b ltac:(lia)) as Y.
 pose proof (capacity _ _ _ _ _ L N Q (Z.to_nat (8*m-1)) (S(S(S(S a)))) b ltac:(lia)
   ltac:(intros;apply P;lia) ltac:(intros t W;apply A;lia)) as W.
 unfold count in *. cbn [total] in *. lia.
Qed.
Definition bounds env s q i k r:=exists m,1<=m /\ count s q k r=16*m /\
 40*m<=Z.of_nat (r-k) /\
 48*m<=Z.of_nat (r-k)+(PipelineEpochRate.rapid s q (Nat.pred r)-PipelineEpochRate.rapid s q (Nat.pred k)) /\
 (40*m<Z.of_nat (r-k) \/ PipelineEpochPrior.older env s q i k).
Theorem measured init env s j q k r i l :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 PipelineWriteStampPair.ordered env s q j k r i l ->
 PipelineWriteStampSource.tracked s q j i k -> bounds env s q i k r.
Proof.
 intros L N Q O X. destruct (PipelineEpochForty.interval _ _ _ _ _ _ _ _ _ L N Q O) as (m&M&E&D).
 exists m. split;[exact M|]. split;[exact E|]. split;[exact D|].
 destruct O as ([I [U [_ [K J]]]]&A&B&C&R&_).
 destruct k as [|k];[lia|]. destruct r as [|r];[lia|].
 assert (P:forall t,(k<=t<=r)%nat -> MatchDecodeBus.powered (env t)=true)
  by (intros t T;exact (PipelineEpochInterval.powered _ _ _ _ _ _ _ t L I A (proj1 C) ltac:(lia))).
 pose proof (PipelineEpochLaunch.fired _ _ _ k q i (WbRobRetained.prefix _ _ _ _ (S k) L ltac:(lia))
   ltac:(intros a b W;apply N;lia) Q I (proj1 (proj2 C)) (proj1 (proj2 (proj2 C)))) as V.
 pose proof (PipelineEpochLaunch.fired _ _ _ r q l (WbRobRetained.prefix _ _ _ _ (S r) L ltac:(lia))
   ltac:(intros a b W;apply N;lia) Q U (proj1 (proj2 R)) (proj1 (proj2 (proj2 R)))) as W.
 split.
 - exact (PipelineEpochRate.weight s q _ _ _ L N Q k r m ltac:(lia) P V W E).
 - destruct (Z_lt_dec (40*m) (Z.of_nat (S r-S k))) as [Y|Y];[left;exact Y|right].
   exact (PipelineEpochPrior.origin _ _ _ _ _ _ _ L N Q I C X ltac:(lia)
     (start _ _ _ _ q k (S r) m L N Q ltac:(lia) ltac:(intros;apply P;lia) V M E ltac:(lia))).
Qed.
End PipelineEpochLimit.
