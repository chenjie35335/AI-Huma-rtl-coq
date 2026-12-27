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
From Huma Require Import HumaDutPipelineEpochStep HumaDutLdOwnerUpdate HumaDutPipelineWriteStampPair.
Import PipelineWriteStampPair.

From Huma Require Import HumaDutPipelineEpochInterval HumaDutPipelineEpochLaunch
 HumaDutPipelineEpochCount.
Import PipelineEpochCount.

From Huma Require Import HumaDutPipelineEpochGap.
From Huma Require Import HumaDutPipelineEpochWrap.
From Huma Require Import HumaDutPipelineEpochRest HumaDutPipelineEpochDistinct.
Module PipelineEpochFive.
Definition held (s:nat->IFF) q a b:=forall t,(a<=t /\ S(S t)<b)%nat ->
 PipelineEpochStep.launch (fst(s t)) q=true -> LdOwnerUpdate.allocated (fst(s(S(S t)))) q=false.
Section Interval.
Variables (init:State) (env:nat->State) (s:nat->IFF) (h:nat) (q:Z).
Hypotheses (L:DutTrace.legal init env s h) (N:StqFastTypeQPlain.no_atomic s h) (Q:0<=q<64).
Lemma side t: (0<t /\ S t<h)%nat -> MatchDecodeBus.powered (env t)=true ->
 MatchDecodeBus.powered (env (S t))=true ->
 pulse (fst(s t)) q+pulse (fst(s(S t))) q<=1.
Proof.
 intros T P R. exact (PipelineEpochGap.spacing _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S(S t)) L ltac:(lia))
   ltac:(intros x y W;apply N;lia) ltac:(lia) Q P R).
Qed.
Lemma pair t: (0<t /\ S(S t)<h)%nat -> MatchDecodeBus.powered (env t)=true ->
 MatchDecodeBus.powered (env (S t))=true ->
 (PipelineEpochStep.launch (fst(s t)) q=true -> LdOwnerUpdate.allocated (fst(s(S(S t)))) q=false) ->
 1<=pulse (fst(s t)) q -> 1<=pulse (fst(s(S(S t)))) q ->
 LdOwnerUpdate.allocated (fst(s t)) q=true /\ PipelineEpochStep.launch (fst(s(S(S t)))) q=true.
Proof.
 intros T P R A X Y. pose proof (WbRobRetained.prefix _ _ _ _ (S(S(S t))) L ltac:(lia)) as U.
 assert (V:StqFastTypeQPlain.no_atomic s (S(S(S t)))) by (intros x y W;apply N;lia).
 unfold pulse in X,Y.
 destruct (PipelineEpochStep.launch (fst(s t)) q) eqn:F.
 - rewrite (A eq_refl),(PipelineEpochRest.skip _ _ _ _ _ U V ltac:(lia) Q P F) in Y. cbn in Y. lia.
 - destruct (LdOwnerUpdate.allocated (fst(s t)) q) eqn:E;[|cbn in X;lia].
   rewrite (PipelineEpochDistinct.allocated _ _ _ _ _ U V ltac:(lia) Q P R E) in Y.
   destruct (PipelineEpochStep.launch (fst(s(S(S t)))) q);[auto|cbn in Y;lia].
Qed.
Lemma window t: (0<t /\ t+5<=h)%nat ->
 (forall u,(t<=u<t+5)%nat -> MatchDecodeBus.powered (env u)=true) ->
 held s q t (t+5)%nat -> count s q t (t+5)<=2.
Proof.
 intros T P A.
 assert (X:forall u,(t<=u<t+4)%nat -> pulse (fst(s u)) q+pulse (fst(s(S u))) q<=1)
  by (intros;apply side;[lia|apply P;lia|apply P;lia]).
 pose proof (X t ltac:(lia)) as W0. pose proof (X (S t) ltac:(lia)) as W1.
 pose proof (X (S(S t)) ltac:(lia)) as W2. pose proof (X (S(S(S t))) ltac:(lia)) as W3.
 replace (t+5)%nat with (S(S(S(S(S t))))) by lia. unfold count. cbn [total].
 apply Z.nlt_ge. intro B.
 destruct (pair t ltac:(lia) (P t ltac:(lia)) (P (S t) ltac:(lia)) (A t ltac:(lia)) ltac:(lia) ltac:(lia)) as [_ R].
 destruct (pair (S(S t)) ltac:(lia) (P (S(S t)) ltac:(lia)) (P (S(S(S t))) ltac:(lia)) (A (S(S t)) ltac:(lia)) ltac:(lia) ltac:(lia)) as [Y _].
 unfold pulse in W2. rewrite R,Y in W2. destruct (LdOwnerUpdate.allocated _ _),(PipelineEpochStep.launch _ _) in W2;cbn in W2;lia.
Qed.
Lemma short a b:(0<a /\ a<=b<=h /\ b<=a+4)%nat ->
 (forall u,(a<=u<b)%nat -> MatchDecodeBus.powered (env u)=true) ->
 count s q a b<=2.
Proof.
 intros T P. assert (D:b=a \/ b=S a \/ b=S(S a) \/ b=S(S(S a)) \/ b=S(S(S(S a)))) by lia.
 destruct D as [->|[->|[->|[->| ->]]]];unfold count;cbn [total].
 - lia.
 - pose proof (limits (fst(s a)) q). lia.
 - pose proof (side a ltac:(lia) (P a ltac:(lia)) (P (S a) ltac:(lia))). lia.
 - pose proof (side a ltac:(lia) (P a ltac:(lia)) (P (S a) ltac:(lia))).
   pose proof (side (S a) ltac:(lia) (P (S a) ltac:(lia)) (P (S(S a)) ltac:(lia))).
   pose proof (limits (fst(s(S a))) q). lia.
 - pose proof (side a ltac:(lia) (P a ltac:(lia)) (P (S a) ltac:(lia))).
   pose proof (side (S(S a)) ltac:(lia) (P (S(S a)) ltac:(lia)) (P (S(S(S a))) ltac:(lia))). lia.
Qed.
Lemma capacity n a b:(0<a /\ a<=b<=h /\ b<=a+5*n)%nat ->
 (forall u,(a<=u<b)%nat -> MatchDecodeBus.powered (env u)=true) ->
 held s q a b -> count s q a b<=2*Z.of_nat n.
Proof.
 revert a. induction n as [|n IH];intros a T P F.
 - assert (a=b) by lia. subst. unfold count;lia.
 - destruct (le_dec (a+5) b) as [Y|Y].
   + pose proof (window a ltac:(lia) ltac:(intros;apply P;lia) ltac:(intros u U;apply F;lia)).
     specialize (IH (a+5)%nat ltac:(lia) ltac:(intros;apply P;lia) ltac:(intros u U;apply F;lia)).
     unfold count in *. lia.
   + pose proof (short a b ltac:(lia) P). lia.
Qed.
Lemma distance a b m:(0<a<b /\ b<=h)%nat ->
 (forall u,(a<=u<b)%nat -> MatchDecodeBus.powered (env u)=true) ->
 held s q a b -> PipelineEpochStep.launch (fst(s a)) q=true ->
 1<=m -> count s q (S a) b=16*m -> 40*m<=Z.of_nat (b-S a).
Proof.
 intros T P F V M C. destruct (le_dec b (a+5*Z.to_nat (8*m))) as [Y|Y];[|lia].
 pose proof (capacity (Z.to_nat (8*m)) a b ltac:(lia) P F) as G.
 assert (1<=pulse (fst(s a)) q) by (unfold pulse;rewrite V;destruct (LdOwnerUpdate.allocated _ _);cbn;lia).
 unfold count in *. cbn [total] in C. lia.
Qed.
End Interval.
Definition reuse (s:nat->IFF) q a b:=exists t,(a<=t /\ S(S t)<b)%nat /\
 PipelineEpochStep.launch (fst(s t)) q=true /\ LdOwnerUpdate.allocated (fst(s(S(S t)))) q=true.
Lemma split_interval s q a b:held s q a b \/ reuse s q a b.
Proof.
 induction b as [|b IH];[left;intros t T;lia|].
 destruct IH as [H|(t&T&V&A)];[|right;exists t;split;[lia|auto]].
 destruct (le_dec (a+2) b) as [Y|Y];[|left;intros t T;lia].
 destruct b as [|[|b]];try lia.
 destruct (PipelineEpochStep.launch (fst(s b)) q && LdOwnerUpdate.allocated (fst(s(S(S b)))) q) eqn:E.
 - right. exists b. split;[lia|exact (andb_prop _ _ E)].
 - left. intros t T F. destruct (Nat.eq_dec t b) as [->|D];[now rewrite F,andb_true_l in E|exact (H t ltac:(lia) F)].
Qed.
Theorem alternative init env s j q k r i l:
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 0<=q<64 -> PipelineWriteStampPair.ordered env s q j k r i l ->
 exists m,1<=m /\ count s q k r=16*m /\
 (40*m<=Z.of_nat (r-k) \/ reuse s q (Nat.pred k) r).
Proof.
 intros L N Q O. destruct (PipelineEpochWrap.elapsed _ _ _ _ _ _ _ _ _ L N Q O) as [(m&R&Z&U) _].
 exists m. split;[exact R|]. split;[exact Z|].
 destruct (split_interval s q (Nat.pred k) r) as [H|H];[left|auto].
 destruct O as ([I [_ [D [K J]]]]&X&Y&[B [C [G _]]]&_).
 destruct k as [|k];[lia|].
 pose proof (PipelineEpochLaunch.fired _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S k) L ltac:(lia))
   ltac:(intros a b W;apply N;lia) Q I C G) as F.
 refine (distance _ _ _ _ _ L N Q k r m ltac:(lia) _ H F R Z).
 intros t T. exact (PipelineEpochInterval.powered _ _ _ _ _ _ _ t L I X B ltac:(lia)).
Qed.
End PipelineEpochFive.
