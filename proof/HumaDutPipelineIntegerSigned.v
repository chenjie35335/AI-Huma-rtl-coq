From coqutil.Z Require Import BitOps.
From Coq Require Import ZArith Bool Lia.
From Huma Require Import HumaDutExAlu HumaDutShiftRef HumaDutExCompare HumaDutSeqCompare HumaMul HumaDiv.
Local Open Scope Z_scope.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Semantics.
From Huma Require Import HumaDutPipelineIntegerBits HumaDutPipelineIntegerRaised.
Module PipelineIntegerSigned.
Import PipelineIntegerBits PipelineIntegerRaised.
Definition fit a b r := -Z.abs b<r<Z.abs b /\ (0<=a -> 0<=r) /\ (a<=0 -> r<=0).
Definition word x:=-2^31<=x<2^31.
Definition num:=Divider.number true.
Definition stable (rem:bool) a b u v:=
 if b=?0 then rem=true -> a=u else
 let x:=num a in let y:=num b in
 if rem then
   let r:=if v=?0 then num u else Z.rem (num u) (num v) in
   fit x y r /\ (y | x-r)
 else let q:=if v=?0 then -1 else Z.quot (num u) (num v) in
   if Z.abs q=?2^31 then x= -2^31 /\ Z.abs y=1 else fit x y (x-y*q).
Lemma bounds a:0<=a<2^32 -> word (num a) /\ num a mod 2^32=a /\ (a<>0 -> num a<>0).
Proof.
 intro A. unfold num,Divider.number,Divider.neg,Divider.high,Divider.radix,word.
 cbn [andb]. destruct (Z.leb_spec 2147483648 a).
 - assert (E:(a-4294967296) mod 2^32=a) by
    (symmetry;apply (Z.mod_unique _ _ (-1) _);[left;lia|lia]). lia.
 - rewrite Z.mod_small by lia. lia.
Qed.
Lemma valid x y:y<>0 -> fit x y (Z.rem x y).
Proof.
 intro Y. split;[pose proof (Z.rem_bound_abs x y Y);lia|].
 split;[apply Z.rem_nonneg|apply Z.rem_nonpos];exact Y.
Qed.
Lemma unique x y q r:y<>0 -> x=y*q+r -> fit x y r ->
 q=Z.quot x y /\ r=Z.rem x y.
Proof.
 intros Y E (R&H&L). pose proof (Z.quot_rem x y Y).
 destruct (valid x y Y) as (B&J&K).
 assert (D:-Z.abs y<r-Z.rem x y<Z.abs y) by lia.
 assert (Q:q=Z.quot x y).
 { destruct (Z.lt_trichotomy q (Z.quot x y)) as [N|[N|N]];[|exact N|];
   destruct (Z_lt_dec y 0);[rewrite Z.abs_neq in D by lia|rewrite Z.abs_eq in D by lia|rewrite Z.abs_neq in D by lia|rewrite Z.abs_eq in D by lia];nia. }
 subst q. split;[reflexivity|lia].
Qed.
Lemma quotient x y q:y<>0 -> (Z.quot x y=q <-> fit x y (x-y*q)).
Proof.
 intro Y. split.
 - intros <-. replace (x-y*Z.quot x y) with (Z.rem x y) by (pose proof (Z.quot_rem x y Y);lia).
   exact (valid x y Y).
 - intro D. symmetry. exact (proj1 (unique x y q (x-y*q) Y ltac:(ring) D)).
Qed.
Lemma residue x y r:y<>0 -> (Z.rem x y=r <-> fit x y r /\ (y|x-r)).
Proof.
 intro Y. split.
 - intros <-. split;[apply valid;exact Y|]. exists (Z.quot x y). pose proof (Z.quot_rem x y Y). nia.
 - intros [D [q E]]. symmetry. exact (proj2 (unique x y q r Y ltac:(nia) D)).
Qed.
Lemma limit x y:word x -> y<>0 -> Z.abs (Z.quot x y)<=2^31.
Proof.
 unfold word. intros X Y. rewrite <-Z.quot_abs by lia.
 apply Z.quot_le_upper_bound;lia.
Qed.
Lemma edge x y:word x -> y<>0 -> (Z.abs (Z.quot x y)=2^31 <-> x= -2^31 /\ Z.abs y=1).
Proof.
 unfold word. intros X Y. split.
 - intro D. assert (N:Z.abs y=1).
   { destruct (Z.eq_dec (Z.abs y) 1) as [H|H];[exact H|].
     assert (Z.abs (Z.quot x y)<=2^31-1).
     { rewrite <-Z.quot_abs by lia. apply Z.quot_le_upper_bound;lia. } lia. }
   rewrite <-Z.quot_abs,N,Z.quot_1_r in D by lia. lia.
 - intros [-> N]. rewrite <-Z.quot_abs,N,Z.quot_1_r by lia. reflexivity.
Qed.
Lemma same x r:word x -> word r -> (x mod 2^32=r mod 2^32 <-> x=r).
Proof.
 unfold word. intros X R. pose proof (Z.div_mod x (2^32) ltac:(lia)).
 pose proof (Z.div_mod r (2^32) ltac:(lia)). split;[lia|intros ->;reflexivity].
Qed.
Lemma rem_word x y:word y -> y<>0 -> word (Z.rem x y).
Proof. unfold word. intros B Y. pose proof (Z.rem_bound_abs x y Y). lia. Qed.
Lemma div_case x y q:word x -> y<>0 -> Z.abs q<=2^31 ->
 (none32 (Z.quot x y-q) <->
 if Z.abs q=?2^31 then x= -2^31 /\ Z.abs y=1 else fit x y (x-y*q)).
Proof.
 intros X Y Q. pose proof (limit x y X Y) as H.
 unfold none32. pose proof (Z.div_mod (Z.quot x y-q) (2^32) ltac:(lia)).
 pose proof (Z.mod_pos_bound (Z.quot x y-q) (2^32) ltac:(lia)).
 destruct (Z.eqb_spec (Z.abs q) (2^31)).
 - rewrite <-(edge _ _ X Y). lia.
 - rewrite <-(quotient _ _ _ Y). lia.
Qed.
Lemma exact rem a b u v:up a u -> up b v ->
 (divide true rem a b u v <-> stable rem a b u v).
Proof.
 intros (_&U&A) (_&V&B).
 destruct (bounds a ltac:(lia)) as [Ax _].
 destruct (bounds b ltac:(lia)) as (By&_&Y).
 destruct (bounds u ltac:(lia)) as (Ur&Reduced&_).
 destruct (bounds v ltac:(lia)) as (Vs&_&S0).
 unfold divide,PipelineIntegerBits.remainder,PipelineIntegerBits.quotient,stable.
 fold num. cbv zeta.
 destruct (Z.eqb_spec b 0) as [E|E].
 - assert (v=0) by lia. rewrite H. destruct rem;[tauto|]. split;[discriminate|intro;reflexivity].
 - specialize (Y E). destruct rem.
   + pose proof (rem_word (num a) _ By Y) as R.
     destruct (Z.eqb_spec v 0) as [Z|Z].
     * rewrite <-Reduced at 1. rewrite (same _ _ R Ur). exact (residue _ _ _ Y).
     * rewrite (same _ _ R (rem_word _ _ Vs (S0 Z))). exact (residue _ _ _ Y).
   + destruct (Z.eqb_spec v 0) as [Z|Z].
     * exact (div_case _ _ (-1) Ax Y ltac:(lia)).
     * exact (div_case _ _ _ Ax Y (limit _ _ Ur (S0 Z))).
Qed.
End PipelineIntegerSigned.
