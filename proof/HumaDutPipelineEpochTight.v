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
From Huma Require Import HumaDutPipelineEpochStep HumaDutPipelineWriteStampPair.
Import PipelineWriteStampPair.

From Huma Require Import HumaDutPipelineEpochInterval HumaDutPipelineEpochLaunch
 HumaDutPipelineEpochCount.
Import PipelineEpochCount.

From Huma Require Import HumaDutPipelineEpochGap.
From Huma Require Import HumaDutPipelineEpochWrap.
Module PipelineEpochTight.
Definition full (s:nat->IFF) q a b:=forall t,(a<=t<b)%nat ->
 pulse (fst(s t)) q+pulse (fst(s(S t))) q=1.
Lemma saturated init env s h q a b :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h ->
 (0<a<b /\ b<h)%nat -> 0<=q<64 ->
 (forall t,(a<=t<=b)%nat -> MatchDecodeBus.powered (env t)=true) ->
 PipelineEpochStep.launch (fst(s a)) q=true ->
 2*count s q (S a) (S b)=Z.of_nat (b-a) -> full s q a b.
Proof.
 intros L N T Q P V C.
 assert (D:forall r,(a<=r<=b)%nat ->
    2*count s q (S a) (S r)-pulse (fst(s r)) q+1<=Z.of_nat (r-a)).
 { intros r R. pose proof (PipelineEpochGap.density init env s h q a (S r) L N ltac:(lia) Q
     ltac:(intros;apply P;lia) V) as G. cbn [Nat.pred] in G. lia. }
 assert (F:forall r,(a<=r<b)%nat -> pulse (fst(s r)) q+pulse (fst(s(S r))) q<=1).
 { intros r R. exact (PipelineEpochGap.spacing _ _ _ _ q
    (WbRobRetained.prefix _ _ _ _ (S(S r)) L ltac:(lia))
    ltac:(intros x y W;apply N;lia) ltac:(lia) Q (P r ltac:(lia)) (P (S r) ltac:(lia))). }
 assert (X:forall r,(a<=r<=b)%nat ->
    2*count s q (S a) (S r)-pulse (fst(s r)) q+1=Z.of_nat (r-a) -> full s q a r).
 { intros r. induction r as [|r IH];intros R Y t W;[lia|].
   pose proof (D r ltac:(lia)) as G. pose proof (F r ltac:(lia)) as M.
   unfold count in *. cbn [total] in *. destruct (Nat.eq_dec t r) as [->|Z];[lia|].
   apply IH;lia. }
 apply X;[lia|]. pose proof (D b ltac:(lia)).
 destruct b as [|b];[lia|]. pose proof (F b ltac:(lia)). pose proof (limits (fst(s b)) q). lia.
Qed.
Lemma minimum init env s j q k r i l :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 0<=q<64 -> PipelineWriteStampPair.ordered env s q j k r i l ->
 (r-k=32)%nat -> full s q (Nat.pred k) (Nat.pred r).
Proof.
 intros L N Q O T.
 destruct (PipelineEpochWrap.elapsed _ _ _ _ _ _ _ _ _ L N Q O) as [(m&R&Z&U) _].
 destruct O as ([I [_ [D [K J]]]]&X&Y&[B [C [G _]]]&_).
 destruct k as [|k];[lia|]. destruct r as [|r];[lia|].
 assert (P:forall t,(k<=t<S j)%nat -> MatchDecodeBus.powered (env t)=true)
  by (intros t Yt;exact (PipelineEpochInterval.powered _ _ _ _ _ _ _ t L I X B ltac:(lia))).
 pose proof (PipelineEpochLaunch.fired _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S k) L ltac:(lia))
   ltac:(intros a b W;apply N;lia) Q I C G) as F.
 exact (saturated init env s (S j) q k r L N ltac:(lia) Q ltac:(intros;apply P;lia) F ltac:(lia)).
Qed.
End PipelineEpochTight.
