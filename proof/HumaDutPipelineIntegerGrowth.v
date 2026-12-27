From coqutil.Z Require Import BitOps.
From Coq Require Import ZArith Bool Lia.
From Huma Require Import HumaDutExAlu HumaDutShiftRef HumaDutExCompare HumaDutSeqCompare HumaMul HumaDiv.
Local Open Scope Z_scope.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Semantics.
From Huma Require Import HumaDutPipelineIntegerBits HumaDutPipelineIntegerRaised.
Module PipelineIntegerGrowth.
Import PipelineIntegerBits PipelineIntegerRaised.
Definition added a u i:=Z.testbit a i=true /\ Z.testbit u i=false.
Definition visible c a b u v i:=
 match c with
 | ExAlu.AND=>(added a u i /\ Z.testbit b i=true) \/ (added b v i /\ Z.testbit a i=true)
 | ExAlu.OR=>(added a u i /\ Z.testbit v i=false) \/ (added b v i /\ Z.testbit u i=false)
 | _=>False
 end.
Definition preserved c a b u v:=
 match c with
 | ExAlu.ADD=>(a=u /\ b=v) \/ a-u+(b-v)=2^32
 | ExAlu.SUB | ExAlu.XOR=>a-u=b-v
 | _=>forall i,0<=i<32 -> ~visible c a b u v i
 end.
Lemma mask a u:Z.lor a u=a -> Z.lxor a u=a-u.
Proof.
 intro O. assert (D:Z.land (Z.lxor a u) u=0).
 { apply Z.bits_inj_0. intro i. rewrite Z.land_spec,Z.lxor_spec.
   pose proof (f_equal (fun z=>Z.testbit z i) O) as H. cbn beta in H. rewrite Z.lor_spec in H.
   destruct (Z.testbit a i),(Z.testbit u i);simpl in *;congruence. }
 assert (E:Z.lxor a u+u=a).
 { rewrite Z.add_nocarry_lxor by exact D. apply Z.bits_inj. intro i. rewrite !Z.lxor_spec.
   destruct (Z.testbit a i),(Z.testbit u i);reflexivity. }
 lia.
Qed.
Lemma observe c a b u v:up a u -> up b v -> (c=ExAlu.AND \/ c=ExAlu.OR) ->
 (alu c a b u v <-> preserved c a b u v).
Proof.
 intros [L _] [R _] Kind. rewrite <-alu_ok. unfold ExAlu.result. rewrite window.
 assert (Test:forall i,Z.testbit (ExAlu.operation c a b) i=Z.testbit (ExAlu.operation c u v) i <->
    ~visible c a b u v i).
 { intro i. pose proof (f_equal (fun z=>Z.testbit z i) L) as X.
   pose proof (f_equal (fun z=>Z.testbit z i) R) as Y.
   cbn beta in X,Y. rewrite Z.lor_spec in X,Y.
   destruct Kind as [->| ->];cbn [ExAlu.operation visible];unfold added;
   rewrite ?Z.land_spec,?Z.lor_spec;
   destruct (Z.testbit a i),(Z.testbit b i),(Z.testbit u i),(Z.testbit v i);simpl in *;intuition discriminate. }
 destruct Kind as [->| ->];split;intros G i B;apply Test;exact (G i B).
Qed.
Lemma operation c a b u v:up a u -> up b v ->
 (alu c a b u v <-> preserved c a b u v).
Proof.
 intros A B. destruct c;try solve [apply observe;auto].
 all:destruct A as (X&I&J);destruct B as (Y&K&L);cbn [alu preserved].
 - unfold none32. set (z:=a-u+(b-v)). pose proof (Z.div_mod z (2^32) ltac:(lia)).
   pose proof (Z.mod_pos_bound z (2^32) ltac:(lia)). lia.
 - rewrite <-sub. rewrite !Z.mod_small by lia. reflexivity.
 - rewrite (mask _ _ X),(mask _ _ Y),<-bits. rewrite !Z.mod_small by lia. reflexivity.
Qed.
Definition flips (sign:bool) a u:=sign && (u<?2^31) && (2^31<=?a).
Definition change_by sign a u:=a-u-(if flips sign a u then 2^32 else 0).
Lemma signed x:0<=x<2^32 ->
 SeqCompare.signed x=x-(if x<?2^31 then 0 else 2^32).
Proof.
 intro X. unfold SeqCompare.signed,signExtend. change (32-1) with 31.
 pose proof (Z.div_mod (x+2^31) (2^32) ltac:(lia)).
 pose proof (Z.mod_pos_bound (x+2^31) (2^32) ltac:(lia)). destruct (Z.ltb_spec x (2^31));lia.
Qed.
Lemma amount sign a u:up a u -> num sign a=num sign u+change_by sign a u.
Proof.
 intros (_&A&B). unfold change_by,flips,num. destruct sign;[|simpl;lia].
 rewrite !signed by lia. destruct (Z.ltb_spec a (2^31)),(Z.ltb_spec u (2^31)),(Z.leb_spec (2^31) a);simpl;lia.
Qed.
(* Only a relative displacement that crosses the original gap changes SLT. *)
Definition crosses sign a b u v:=
 let gap:=num sign v-num sign u in
 let shift:=change_by sign a u-change_by sign b v in
 if 0<?shift then 0<gap<=shift else shift<gap<=0.
Lemma compare_exact sign a b u v:up a u -> up b v ->
 (compare sign a b u v <-> ~crosses sign a b u v).
Proof.
 intros A B. unfold compare,crosses. rewrite (amount _ _ _ A),(amount _ _ _ B).
 cbv zeta. destruct (Z.ltb_spec 0 (change_by sign a u-change_by sign b v));lia.
Qed.
End PipelineIntegerGrowth.
