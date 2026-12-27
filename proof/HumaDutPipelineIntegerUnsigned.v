From coqutil.Z Require Import BitOps.
From Coq Require Import ZArith Bool Lia.
From Huma Require Import HumaDutExAlu HumaDutShiftRef HumaDutExCompare HumaDutSeqCompare HumaMul HumaDiv.
Local Open Scope Z_scope.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Semantics.
From Huma Require Import HumaDutPipelineIntegerBits HumaDutPipelineIntegerRaised.
Module PipelineIntegerUnsigned.
Import PipelineIntegerBits PipelineIntegerRaised.
Definition stable (rem:bool) a b u v:=
 if b=?0 then rem=true -> a=u else
 if rem then (if v=?0 then u<b /\ (b | a-u) else (b | a-u+(u/v)*(v-b)))
 else if v=?0 then a=2^32-1 /\ b=1
 else let d:=(b-v)*(u/v) in d<=a-u+u mod v<d+b.
Lemma quotient_range x y:0<=x<2^32 -> 0<y -> 0<=x/y<=x.
Proof.
 intros X Y. pose proof (Z.div_pos x y ltac:(lia) Y).
 pose proof (Z.div_mod x y ltac:(lia)). pose proof (Z.mod_pos_bound x y Y). nia.
Qed.
Lemma same_rem a b r:0<b -> 0<=r<b -> (a mod b=r <-> (b | a-r)).
Proof.
 intros B R. split.
 - intro H. exists (a/b). pose proof (Z.div_mod a b ltac:(lia)). nia.
 - intros [q Q]. symmetry. apply (Z.mod_unique a b q r);[auto|nia].
Qed.
Lemma exact rem a b u v:up a u -> up b v ->
 (divide false rem a b u v <-> stable rem a b u v).
Proof.
 intros (_&U&A) (_&V&B).
 unfold divide,remainder,quotient,stable,Divider.number,Divider.neg. cbn [andb].
 destruct (Z.eqb_spec b 0) as [E|E].
 - assert (v=0) by lia. rewrite H. destruct rem;[tauto|]. split;[discriminate|intro;reflexivity].
 - pose proof (quotient_range a b ltac:(lia) ltac:(lia)) as Qa.
   pose proof (Z.div_mod a b E) as Da. pose proof (Z.mod_pos_bound a b ltac:(lia)) as Ra.
   destruct (Z.eqb_spec v 0) as [Z|Z].
   + subst v. destruct rem.
     * rewrite Z.rem_mod_nonneg by lia. rewrite Z.mod_small by lia.
       split.
       -- intro H. split;[lia|]. apply (proj1 (same_rem a b u ltac:(lia) ltac:(lia)));exact H.
       -- intros [R I];[exact (proj2 (same_rem a b u ltac:(lia) ltac:(lia)) I)].
     * rewrite Z.quot_div_nonneg by lia. rewrite <-sub,(Z.mod_small (a/b) (2^32) ltac:(lia)).
       change ((-1) mod 2^32) with (2^32-1). split;intro H;nia.
   + pose proof (quotient_range u v ltac:(lia) ltac:(lia)) as Qu.
     pose proof (Z.div_mod u v Z) as Du. pose proof (Z.mod_pos_bound u v ltac:(lia)) as Ru.
     destruct rem.
     * rewrite !Z.rem_mod_nonneg by lia. rewrite !Z.mod_small by lia.
       replace (a-u+u/v*(v-b)) with (a-u mod v-b*(u/v)) by nia.
       rewrite (Z.mod_small (u mod v) (2^32) ltac:(lia)).
       rewrite (same_rem a b (u mod v) ltac:(lia) ltac:(lia)).
       split;[intro H;destruct H as [q Q];exists (q-u/v);nia|].
       intros [q Q]. exists (q+u/v). nia.
     * rewrite !Z.quot_div_nonneg by lia. rewrite <-sub,!Z.mod_small by lia.
       split.
       -- intro H. rewrite H in Da. nia.
       -- intro H. symmetry. apply (Z.div_unique a b (u/v) (a-b*(u/v)));[left;nia|ring].
Qed.
End PipelineIntegerUnsigned.
