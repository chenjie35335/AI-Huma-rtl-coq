From coqutil.Z Require Import BitOps.
From Coq Require Import ZArith Bool Lia.
From Huma Require Import HumaDutExAlu HumaDutShiftRef HumaDutExCompare HumaDutSeqCompare HumaMul HumaDiv.
Local Open Scope Z_scope.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Semantics.
From Huma Require Import HumaDutPipelineIntegerBits HumaDutPipelineIntegerRaised.
Module PipelineIntegerHigh.
Import PipelineIntegerBits PipelineIntegerRaised.
Definition stable c a b u v:=
 let spare:=2^32-HumaMul.product c u v mod 2^32 in
 let rise:=HumaMul.product c a b-HumaMul.product c u v in
 match c with
 | HumaMul.MUL => rise=0 \/ (2^32<=rise /\ (2^32 | rise))
 | HumaMul.MULHU => rise<spare
 | _ => spare-2^32<=rise<spare
 end.
Lemma signed x:0<=x<2^32 -> -2^31<=signExtend 32 x<2^31.
Proof.
 intro X. unfold signExtend. change (32-1) with 31.
 pose proof (Z.mod_pos_bound (x+2^31) (2^32) ltac:(lia)). lia.
Qed.
Lemma signed_product c x y:c=HumaMul.MULH \/ c=HumaMul.MULHSU ->
 0<=x<2^32 -> 0<=y<2^32 -> -2^63<=HumaMul.product c x y<2^63.
Proof.
 intros [->| ->] X Y;pose proof (signed x X);pose proof (signed y Y);
 unfold HumaMul.product,HumaMul.operand;cbn [HumaMul.s1 HumaMul.s2];nia.
Qed.
Lemma bucket a u l:l<=a/2^32<l+2^32 -> l<=u/2^32<l+2^32 ->
 ((a/2^32) mod 2^32=(u/2^32) mod 2^32 <->
  0<=u mod 2^32+(a-u)<2^32).
Proof.
 intros A U. pose proof (Z.div_mod a (2^32) ltac:(lia)).
 pose proof (Z.mod_pos_bound a (2^32) ltac:(lia)).
 pose proof (Z.div_mod u (2^32) ltac:(lia)).
 pose proof (Z.div_mod (a/2^32) (2^32) ltac:(lia)).
 pose proof (Z.div_mod (u/2^32) (2^32) ltac:(lia)).
 split;[lia|]. intro D. assert (a/2^32=u/2^32) by lia. now rewrite H4.
Qed.
Lemma high_signed c a b u v:c=HumaMul.MULH \/ c=HumaMul.MULHSU -> up a u -> up b v ->
 (product c a b u v <-> stable c a b u v).
Proof.
 intros C (_&U&A) (_&V&B).
 pose proof (signed_product c a b C ltac:(lia) ltac:(lia)) as X.
 pose proof (signed_product c u v C ltac:(lia) ltac:(lia)) as Y.
 pose proof (Z.div_mod (HumaMul.product c a b) (2^32) ltac:(lia)).
 pose proof (Z.mod_pos_bound (HumaMul.product c a b) (2^32) ltac:(lia)).
 pose proof (Z.div_mod (HumaMul.product c u v) (2^32) ltac:(lia)).
 pose proof (Z.mod_pos_bound (HumaMul.product c u v) (2^32) ltac:(lia)).
 pose proof (bucket (HumaMul.product c a b) (HumaMul.product c u v) (-(2^31)) ltac:(lia) ltac:(lia)) as D.
 rewrite <-product_ok. destruct C as [->| ->];cbn [HumaMul.expected stable];rewrite D;lia.
Qed.
Lemma exact c a b u v:up a u -> up b v ->
 (product c a b u v <-> stable c a b u v).
Proof.
 intros A B. destruct c;try solve [apply high_signed;auto].
 all:destruct A as (_&U&X);destruct B as (_&V&Y);rewrite <-product_ok;
   unfold stable,HumaMul.expected,HumaMul.product,HumaMul.operand;cbn [HumaMul.s1 HumaMul.s2].
 - rewrite sub. unfold none32. rewrite Z.mod_divide by lia.
   assert (T:u*v<=a*b) by nia.
   split;[|intros [Z|[_ Z]];[rewrite Z;apply Z.divide_0_r|exact Z]].
   intro H. destruct (Z.eq_dec (a*b-u*v) 0) as [E|N];[now left|].
   right. split;[exact (Z.divide_pos_le (2^32) (a*b-u*v) ltac:(lia) H)|exact H].
 - assert (T:0<=u*v<=a*b /\ a*b<2^64) by nia.
   pose proof (Z.div_mod (a*b) (2^32) ltac:(lia)).
   pose proof (Z.mod_pos_bound (a*b) (2^32) ltac:(lia)).
   pose proof (Z.div_mod (u*v) (2^32) ltac:(lia)).
   pose proof (Z.mod_pos_bound (u*v) (2^32) ltac:(lia)).
   rewrite (bucket (a*b) (u*v) 0 ltac:(lia) ltac:(lia)). lia.
Qed.
End PipelineIntegerHigh.
