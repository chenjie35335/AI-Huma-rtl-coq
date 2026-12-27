From Stdlib Require Import Bool Lia Arith.
From Huma Require Import HumaDutPipelineOrder.
Module PipelineSlot.
Import PipelineOrder.
Section Stage.
Variables (valid push emit:nat->bool) (last:nat->option nat).
Variable horizon:nat.
Hypothesis save : forall k,last (S k)=if push k then Some k else last k.
Hypothesis stale : forall k t,last k=Some t -> t<k.
Hypothesis flow : forall k,0<k<horizon ->
 (if emit k then 1 else 0)+(if valid (S k) then 1 else 0) <=
 (if push k then 1 else 0)+(if valid k then 1 else 0).
Definition origin k := if valid k then last k else Some k.
Definition output k t := 0<k<=horizon /\ emit k=true /\ origin k=Some t.
Lemma earlier k t : origin k=Some t -> t<=k /\ (valid k=true -> t<k).
Proof.
 unfold origin. destruct (valid k) eqn:E.
 - intro H. pose proof (stale _ _ H). lia.
 - intros H. inversion H. split;[lia|discriminate].
Qed.
Lemma after a t b u : output a t -> a<b<=horizon ->
 valid b=true -> last b=Some u -> t<u.
Proof.
 intros (A&E&O). pose proof (earlier _ _ O) as [T D].
 induction b as [|b IH];intros B V U;[lia|].
 pose proof (flow b ltac:(lia)) as F. rewrite V in F. rewrite save in U.
 destruct (push b) eqn:P.
 - injection U as <-. destruct (Nat.eq_dec a b) as [->|N];[|lia].
   rewrite E in F. apply D. destruct (valid b);[reflexivity|cbn in F;lia].
 - assert (X:valid b=true) by (destruct (valid b),(emit b);cbn in F;auto;lia).
   assert (Y:a<>b) by (intro R;subst b;rewrite E,X in F;cbn in F;lia).
   exact (IH ltac:(lia) X U).
Qed.
Theorem chronological : ordered output.
Proof.
 intros a b t u L A [B [_ U]]. unfold origin in U. destruct (valid b) eqn:V.
 - exact (after a t b u A ltac:(lia) V U).
 - injection U as <-. pose proof (earlier _ _ (proj2 (proj2 A))). lia.
Qed.
End Stage.
End PipelineSlot.
