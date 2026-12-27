From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutPipelineRetryPins.
From Huma Require Import HumaDutPipelineRetryEntry.
Import PipelineRetryPins PipelineRetryEntry.
From Huma Require Import HumaDutPipelineRetryLatch HumaDutPipelineRetryRoute HumaDutPipelineRetry
 HumaDutPipelineWriteCache HumaDutWbRobRetained.
Import WbRobRetained PipelineRetryLatch.
From Huma Require Import HumaDutPipelineRetryCause HumaDutPipelineRetryPrior
 HumaDutPipelineRetryTrail.
From Huma Require Import HumaDutPipelineRetryLower HumaDutPipelineRetryDescent
 HumaDutPipelineRetryKept HumaDutPipelineWriteSpell.
Import PipelineRetryLower PipelineRetryDescent.
From Huma Require Import HumaDutPipelineRetryBank.
Module PipelineRetryGap.
Definition source (s:nat->IFF) i a b:=exists t l,(a<=t<b /\ 14<=l<=i)%nat /\ boundary (fst(s t)) (fst(s(S t))) l.
Definition trigger st aft i:=(fresh st i && pending aft i) ||
  (negb (flag st (id (key i))) && (flag st (id (hazard (lane i))) && issue aft i)).
Lemma trigger_ok st aft i:trigger st aft i=true <-> boundary st aft i.
Proof.
 unfold trigger,boundary,incoming,refill,ready_key.
 rewrite orb_true_iff,!andb_true_iff,negb_true_iff. reflexivity.
Qed.
Section Window.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j i k:nat).
Hypotheses (L:DutTrace.legal init env s j) (I:(14<=i<18)%nat)
 (J:(k+(i-13)<=j)%nat)
 (quiet:~source s i k (k+(i-13))).
Lemma clear t l:(k<=t<k+(i-13))%nat -> (14<=l<=i)%nat ->
 pending (fst(s(S t))) l=true -> fresh (fst(s t)) l=false.
Proof.
 intros T A P. destruct (fresh (fst(s t)) l) eqn:F;[|reflexivity].
 exfalso. apply quiet. exists t,l. split;[lia|left;exact (conj F P)].
Qed.
Lemma previous t l:(k<t<=k+(i-13))%nat -> (14<=l<=i)%nat ->
 pending (fst(s t)) l=true -> pending (fst(s(S k))) l=true.
Proof.
 induction t as [|t IH];[lia|]. intros T B E. destruct (Nat.eq_dec k t) as [->|D];[assumption|].
 apply IH;try lia. destruct (pending (fst(s t)) l) eqn:X;[reflexivity|].
 pose proof (PipelineRetryPrior.absent _ _ _ _ l (prefix _ _ _ _ (S t) L ltac:(lia)) ltac:(lia)
    (clear t l ltac:(lia) B E) X) as A. congruence.
Qed.
Lemma prior t l:(k<=t<k+(i-13))%nat -> (14<=l<=i)%nat ->
 no_block (fst(s t)) l -> pending (fst(s(S t))) l=true ->
 exists u,(14<=u<l)%nat /\ pending (fst(s t)) u=true /\ no_block (fst(s t)) u.
Proof.
 intros T B N E. pose proof (prefix _ _ _ _ (S t) L ltac:(lia)) as P.
 pose proof (clear t l T B E) as F.
 unfold pending in E. rewrite (ready _ _ _ _ l P ltac:(lia) N F) in E. cbn [orb] in E.
 destruct (conflict _ _ _ _ l P ltac:(lia) E) as [A G].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ P)) as [d H].
 destruct (cause _ _ H l ltac:(lia) F A G) as [R0 [X|[n Y]]].
 - exfalso. apply quiet. exists t,l. split;[lia|right;exact (conj R0 (conj X E))].
 - pose proof (proj1 (proj2 Y)) as R. pose proof (proj2 (proj2 (proj2 (proj2 Y)))) as K.
   exists (other l n). split;[exact R|]. split;[exact (actual _ _ H (other l n) ltac:(lia) K)|].
   unfold ready_key in K. destruct (PipelineRetryRoute.selection _ _ H (other l n) ltac:(lia)) as (_&_&X&_).
   rewrite X in K. unfold PipelineRetryRoute.new_,PipelineRetryRoute.old,PipelineRetryRoute.open_ in K.
   unfold no_block. destruct (flag (fst(s t)) (id (blocked (lane (other l n))))) eqn:Z;[|reflexivity].
   rewrite andb_false_r in K. discriminate K.
Qed.
Lemma occupied t l:(k<t<=k+(i-13))%nat -> (14<=l<=i)%nat -> pending (fst(s t)) l=true ->
 (t+13<=k+l)%nat /\ ((t+13=k+l)%nat -> forall x,(14<=x<=l)%nat -> pending (fst(s(S k))) x=true).
Proof.
 revert l. induction t as [|t IH];[lia|]. intros l T B E.
 pose proof (previous (S t) l T B E) as D.
 destruct (Nat.eq_dec t k) as [->|A].
 - split;[lia|intros M x X;replace x with l by lia;assumption].
 - destruct t as [|t];[lia|].
 pose proof (clear (S t) l ltac:(lia) B E) as F.
 assert (P:pending (fst(s(S t))) l=true).
 { destruct (pending (fst(s(S t))) l) eqn:Y;[reflexivity|].
   rewrite (PipelineRetryPrior.absent _ _ _ _ l (prefix _ _ _ _ (S(S t)) L ltac:(lia)) ltac:(lia) F Y) in E. discriminate E. }
 pose proof (PipelineRetryPrior.blocked_by_new _ _ _ _ l (prefix _ _ _ _ (S t) L ltac:(lia)) ltac:(lia)
   P (clear t l ltac:(lia) B P)) as N.
 destruct (prior (S t) l ltac:(lia) B N E) as (u&U&V&_).
 destruct (IH u ltac:(lia) ltac:(lia) V) as [G Y]. split;[lia|].
 intros M x X. destruct (Nat.eq_dec x l) as [->|K];[assumption|apply Y;lia].
Qed.
Lemma descent l:(14<=l<=i)%nat -> no_block (fst(s k)) l ->
 (forall x,(14<=x<=l)%nat -> pending (fst(s(S k))) x=true) -> False.
Proof.
 induction l using lt_wf_ind. intros B N E.
 destruct (prior k l ltac:(lia) B N (E l ltac:(lia))) as (u&U&_&W).
 exact (H u ltac:(lia) ltac:(lia) W (fun x X=>E x ltac:(lia))).
Qed.
Theorem window:no_block (fst(s k)) i -> pending (fst(s(k+(i-13))%nat)) i=false.
Proof.
 intro N. destruct (pending (fst(s(k+(i-13))%nat)) i) eqn:E;[|reflexivity].
 exfalso. exact (descent i ltac:(lia) N (proj2 (occupied (k+(i-13))%nat i ltac:(lia) ltac:(lia) E) ltac:(lia))).
Qed.
End Window.
Lemma decide_source (s:nat->IFF) i a b:source s i a b \/ ~source s i a b.
Proof.
 destruct (existsb (fun t=>existsb (trigger (fst(s t)) (fst(s(S t)))) (seq 14 (i-13))) (seq a (b-a))) eqn:X.
 - left. apply existsb_exists in X as [t [U V]]. apply in_seq in U.
   apply existsb_exists in V as [l [W Y]]. apply in_seq in W. exists t,l;split;[lia|apply trigger_ok;exact Y].
 - right. intros (t&l&T&Y). apply Bool.diff_false_true. rewrite <- X. apply existsb_exists.
   exists t. split;[apply in_seq;lia|]. apply existsb_exists. exists l;split;[apply in_seq;lia|apply trigger_ok;exact Y].
Qed.
Theorem precise init env s j i q k r:DutTrace.legal init env s j -> (14<=i<18)%nat ->
 PipelineWriteSpell.blocked env s i q k r -> (k+(i-13)<r /\ r<=j)%nat ->
 source s i k (k+(i-13)).
Proof.
 intros L I [[K _] [F [_ W]]] T. destruct (decide_source s i k (k+(i-13))%nat) as [Y|Y];[exact Y|].
 pose proof (prefix _ _ _ _ k L ltac:(lia)) as P. destruct (Frame.at_edge _ _ _ _ P) as [d H].
 assert (A:word (fst(s k)) (id PipelineWriteCache.held)=0) by (destruct k;[lia|exact (PipelineWriteCache.empty _ _ _ _ P)]).
 assert (N:no_block (fst(s k)) i) by (unfold no_block;rewrite (PipelineRetryCause.unblocked _ _ H _ I A);exact F).
 pose proof (window init env s j i k L I ltac:(lia) Y N) as D.
 pose proof (PipelineRetryKept.kept _ _ _ _ i q (prefix _ _ _ _ (k+(i-13))%nat L ltac:(lia))
   I ltac:(lia) (proj1 (W (k+(i-13))%nat ltac:(lia)))) as R.
 unfold PipelineRetry.pending in R. congruence.
Qed.
Theorem pressure init env s j i q k r:DutTrace.legal init env s j -> (14<=i<18)%nat ->
 PipelineWriteSpell.blocked env s i q k r -> (k+(i-13)<r /\ r<=j)%nat ->
 PipelineRetryTrail.pressure s i k (k+(i-13)).
Proof.
 intros L I B T. destruct (precise _ _ _ _ _ _ _ _ L I B T) as (t&l&X&[Y|Y]).
 - exists t. split;[lia|right;exists l;split;[lia|exact (proj1 Y)]].
 - destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ t L ltac:(lia))) as [d H].
   exists t. split;[lia|left;exact (proj1 (PipelineRetryBank.matching _ _ H l ltac:(lia) (proj1 (proj2 Y))))].
Qed.
End PipelineRetryGap.
