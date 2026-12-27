From Stdlib Require Import Arith Lia Bool.
From Huma Require Import HumaDutTrace HumaDutFrame HumaDutPipelineOrigin
 HumaDutMatchDecodeBus HumaDutMatchReplay HumaDutMatchPipeEdge.
Module PipelineTimes.
Import MatchDecodeBus MatchReplay MatchPipeEdge PipelineOrigin.
Definition run env t:=powered (env (t:nat)).
Definition decoding s t:=take_decode (at_cycle s t).
Definition renaming s t:=take_rename (at_cycle s t).
Lemma decode env s j a : decode_time env s j=Some a <->
 window (run env) (decoding s) j a.
Proof.
 rewrite (exact_source (run env) (decoding s) (@Some nat) (decode_time env s)
   eq_refl (fun _=>eq_refl)).
 split;[intros (b&W&V);injection V as E;now subst|intro W;exists a;auto].
Qed.
Theorem rename env s j a : rename_time env s j=Some a <->
 exists b, window (run env) (renaming s) j b /\ window (run env) (decoding s) b a.
Proof.
 rewrite (exact_source (run env) (renaming s) (decode_time env s) (rename_time env s)
   eq_refl (fun _=>eq_refl)).
 split;intros (b&W&D);exists b;split;[exact W|apply decode;exact D|exact W|apply decode;exact D].
Qed.
Lemma decode_bounds env s j a:decode_time env s j=Some a -> a<j.
Proof. intro D. exact (proj1 (proj1 (decode _ _ _ _) D)). Qed.
Lemma rename_bounds env s j a:rename_time env s j=Some a -> S a<j.
Proof. intro D. destruct (proj1 (rename _ _ _ _) D) as (b&[J _]&[B _]). lia. Qed.
Theorem dispatch init env s t a : DutTrace.legal init env s t ->
 rename_time env s (S t)=Some a ->
 0<a<t /\ take_decode (at_cycle s a)=true /\
 (forall i,a<=i<=t -> powered (env i)=true) /\
 exists b,a<b<=t /\ take_rename (at_cycle s b)=true /\
 (forall i,a<i<b -> take_decode (at_cycle s i)=false) /\
 (forall i,b<i<=t -> take_rename (at_cycle s i)=false).
Proof.
 intros L A. destruct (proj1 (rename _ _ _ _) A) as (b&(T&R&K&G)&(B&P&D&F)).
 assert (Z:a<>0) by (intro E;subst a;unfold run in P;rewrite (begin_reset _ _ _ _ L) in P;discriminate).
 split;[lia|]. split;[exact D|]. split.
 - intros i I. destruct (Nat.eq_dec i a) as [->|N];[exact P|].
   destruct (Nat.lt_trichotomy i b) as [Y|[->|Y]].
   + exact (proj1 (F i ltac:(lia))).
   + exact R.
   + exact (proj1 (G i ltac:(lia))).
 - exists b. split;[lia|]. split;[exact K|].
   split;intros i I;[exact (proj2 (F i I))|exact (proj2 (G i ltac:(lia)))].
Qed.
End PipelineTimes.
