From Coq Require Import ZArith Bool Lia.
From Huma Require Import HumaDutExAlu HumaDutShiftRef HumaDutExCompare HumaDutSeqCompare HumaMul HumaDiv.
Local Open Scope Z_scope.
Module PipelineIntegerBits.
Definition none32 z := z mod 2^32=0.
Lemma sub a b : a mod 2^32=b mod 2^32 <-> none32 (a-b).
Proof.
 unfold none32. pose proof (Z.div_mod a (2^32) ltac:(lia)).
 pose proof (Z.div_mod b (2^32) ltac:(lia)).
 pose proof (Z.div_mod (a-b) (2^32) ltac:(lia)).
 pose proof (Z.mod_pos_bound a (2^32) ltac:(lia)).
 pose proof (Z.mod_pos_bound b (2^32) ltac:(lia)).
 pose proof (Z.mod_pos_bound (a-b) (2^32) ltac:(lia)). lia.
Qed.
Lemma bits a b : a mod 2^32=b mod 2^32 <-> none32 (Z.lxor a b).
Proof.
 unfold none32. rewrite <-!Z.land_ones by lia. rewrite <- Z.lxor_eq_0_iff.
 assert (E:Z.lxor (Z.land a (Z.ones 32)) (Z.land b (Z.ones 32))=Z.land (Z.lxor a b) (Z.ones 32)).
 { apply Z.bits_inj. intro p. rewrite !Z.lxor_spec,!Z.land_spec,!Z.lxor_spec.
   destruct (Z.testbit a p),(Z.testbit b p),(Z.testbit (Z.ones 32) p);reflexivity. }
 now rewrite E.
Qed.
Definition alu c a b u v :=
 let l:=Z.lxor a u in let r:=Z.lxor b v in
 match c with
 | ExAlu.ADD=>none32 ((a-u)+(b-v))
 | ExAlu.SUB=>none32 ((a-u)-(b-v))
 | ExAlu.AND=> none32 (Z.lxor (Z.land l b) (Z.land u r))
 | ExAlu.OR=> none32 (Z.lxor (Z.land l (Z.lnot b)) (Z.land (Z.lnot u) r))
 | ExAlu.XOR=>none32 (Z.lxor l r)
 end.
Lemma logical a b u v c :
 (c=ExAlu.AND \/ c=ExAlu.OR \/ c=ExAlu.XOR) ->
 (ExAlu.result c a b=ExAlu.result c u v <-> alu c a b u v).
Proof.
 unfold ExAlu.result. rewrite bits. intros [->|[->| ->]];
 cbv beta iota zeta delta [ExAlu.operation alu]; apply iff_refl || idtac.
 all:match goal with |- none32 ?x <-> none32 ?y => assert (V:x=y);[|now rewrite V] end.
 all: apply Z.bits_inj;intro p;destruct (Z_lt_ge_dec p 0) as [N|N];
 [now rewrite !Z.testbit_neg_r by lia|].
 all: repeat first [rewrite Z.lxor_spec |rewrite Z.land_spec|rewrite Z.lor_spec|rewrite Z.lnot_spec by lia];
 destruct (Z.testbit a p),(Z.testbit b p),(Z.testbit u p),(Z.testbit v p);reflexivity.
Qed.
Lemma alu_ok c a b u v:ExAlu.result c a b=ExAlu.result c u v <-> alu c a b u v.
Proof.
 destruct c;try solve [apply logical;auto].
 all:unfold ExAlu.result;rewrite sub;cbn [ExAlu.operation alu].
 - replace (a+b-(u+v)) with (a-u+(b-v)) by ring. reflexivity.
 - replace (a-b-(u-v)) with (a-u-(b-v)) by ring. reflexivity.
Qed.
Definition num (sign:bool) x:=if sign then SeqCompare.signed x else x.
Definition compare sign a b u v := (num sign a < num sign b <-> num sign u < num sign v).
Lemma compare_ok sign a b u v:
 ExCompare.answer sign a b=ExCompare.answer sign u v <-> compare sign a b u v.
Proof.
 unfold ExCompare.answer,compare,num. destruct sign;repeat match goal with |- context [?m <? ?n] => destruct (Z.ltb_spec m n) end;cbn;lia.
Qed.
Lemma window a b : a mod 2^32 = b mod 2^32 <->
 forall p,0<=p<32 -> Z.testbit a p=Z.testbit b p.
Proof.
 rewrite <-!Z.land_ones by lia. split.
 - intros E p P. pose proof (f_equal (fun z=>Z.testbit z p) E) as D. cbn beta in D.
   rewrite !Z.land_spec,Z.ones_spec_low,!andb_true_r in D by lia. exact D.
 - intro E. apply Z.bits_inj. intro p. destruct (Z_lt_ge_dec p 0) as [N|N];[now rewrite !Z.testbit_neg_r by lia|].
   rewrite !Z.land_spec. destruct (Z_lt_ge_dec p 32);[now rewrite E by lia|].
   rewrite Z.ones_spec_high,!andb_false_r by lia. reflexivity.
Qed.
Definition source c a n p:=
 match c with
 | ShiftRef.SLL=> Z.testbit a (p-n)
 | ShiftRef.SRL=> Z.testbit a (p+n)
 | ShiftRef.SRA=> Z.testbit (SeqCompare.signed a) (p+n)
 end.
Definition shift c a n u m:=forall p,0<=p<32 -> source c a n p=source c u m p.
Lemma shift_ok c a n u m: ShiftRef.result c a n=ShiftRef.result c u m <-> shift c a n u m.
Proof.
 unfold ShiftRef.result,shift. rewrite window. destruct c;
 split;intros E p P;specialize (E p P);cbn [source] in *;
 rewrite ?Z.shiftl_spec,?Z.shiftr_spec in * by lia; exact E.
Qed.

Definition delta a b u v := (a-u)*b+u*(b-v).
Definition product c a b u v :=
 let l:=HumaMul.operand (HumaMul.s1 c) in
 let r:=HumaMul.operand (HumaMul.s2 c) in
 let z:=delta (l a) (r b) (l u) (r v) in
 match c with
 | HumaMul.MUL => none32 z
 | _ => none32 (((l u*r v) mod 2^32+z)/2^32)
 end.
Lemma high a b u v :
 (a*b/2^32) mod 2^32=(u*v/2^32) mod 2^32 <->
 none32 (((u*v) mod 2^32+delta a b u v)/2^32).
Proof.
 rewrite sub. unfold delta. rewrite (Z.mod_eq (u*v)) by lia.
 replace (u*v-2^32*(u*v/2^32)+((a-u)*b+u*(b-v))) with (a*b+(-(u*v/2^32))*2^32) by ring.
 rewrite Z.div_add by lia. reflexivity.
Qed.
Lemma product_ok c a b u v:
 HumaMul.expected c a b=HumaMul.expected c u v <-> product c a b u v.
Proof.
 destruct c;[|apply high|apply high|apply high].
 change ((a*b) mod 2^32=(u*v) mod 2^32 <-> none32 (delta a b u v)).
 rewrite sub. unfold delta. replace (a*b-u*v) with ((a-u)*b+u*(b-v)) by ring. reflexivity.
Qed.
Definition quotient sign a b:=if b=?0 then -1 else Z.quot (Divider.number sign a) (Divider.number sign b).
Definition remainder sign a b:=if b=?0 then a else Z.rem (Divider.number sign a) (Divider.number sign b) mod 2^32.
Definition divide sign (rem:bool) a b u v :=
 if rem then remainder sign a b=remainder sign u v
 else none32 (quotient sign a b-quotient sign u v).
Definition divout sign (rem:bool) a b:=
 (if rem then fst else snd) (Divider.reference sign a b).
Lemma divide_ok sign rem a b u v:
 divout sign rem a b=divout sign rem u v <-> divide sign rem a b u v.
Proof.
 unfold divout,divide,Divider.reference,quotient,remainder.
 destruct rem;[|rewrite <-sub];destruct (b=?0),(v=?0);reflexivity.
Qed.
End PipelineIntegerBits.
