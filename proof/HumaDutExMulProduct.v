From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutStatusBits.
From Huma Require HumaMul.
Module ExMulProduct.
Import StatusBits.
Definition extend e a :=
  let t:=double 1 e in let u:=double 2 t in let v:=double 4 u in
  join 64 63 e (join 63 47 (double 8 v) (join 47 39 v
    (join 39 35 u (join 35 33 t (join 33 32 e a))))).
Definition mul e a f b :=
  VExprBinOp VBinMul (Select.sign (extend e a)) (Select.sign (extend f b)).
Definition prefix w (b:bool) x := (if b then 2^w-2^32 else 0)+x.
Lemma parts_add a b w n : 0<=w -> 0<=n -> 0<=a<2^w -> 0<=b<2^n ->
  parts a b w n = a * 2^n + b.
Proof.
  intros W N A B. unfold parts. rewrite (Z.mod_small _ _ A),(Z.mod_small _ _ B).
  assert (D:Z.land (Z.shiftl a n) b = 0).
  { apply Z.bits_inj'. intros i I. rewrite Z.land_spec,Z.bits_0.
    destruct (Z.lt_ge_cases i n).
    - rewrite Z.shiftl_spec_low by lia. reflexivity.
    - rewrite <- (Z.mod_small _ _ B),Z.mod_pow2_bits_high by lia. apply andb_false_r. }
  rewrite <- Z.lxor_lor, <- Z.add_nocarry_lxor by exact D.
  rewrite Z.shiftl_mul_pow2 by lia. reflexivity.
Qed.
Lemma mod_operand x s : 0<=x<2^32 ->
  signExtend 64 (prefix 64 (s && Z.testbit x 31) x mod 2^64) mod 2^64 =
    HumaMul.operand s x mod 2^64.
Proof.
  intro X. rewrite <- (HumaMul.operand_correct x s X), HumaMul.se_mod,Z.mod_mod by lia.
  destruct (s && Z.testbit x 31); unfold prefix,signExtend; cbn [Z.b2z];
    change (0<=x<4294967296) in X.
  - change ((18446744069414584320+x) mod 18446744073709551616 =
      ((4294967296+x+4294967296) mod 8589934592-4294967296) mod 18446744073709551616).
    replace (4294967296+x+4294967296) with (x+1*8589934592) by ring.
    rewrite Z.mod_add,(Z.mod_small x 8589934592) by lia.
    replace (18446744069414584320+x) with (x-4294967296+1*18446744073709551616) by ring.
    rewrite Z.mod_add by lia. reflexivity.
  - change (x mod 18446744073709551616 =
      ((x+4294967296) mod 8589934592-4294967296) mod 18446744073709551616).
    rewrite (Z.mod_small (x+4294967296) 8589934592) by lia.
    now rewrite Z.add_simpl_r.
Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation E := (ev d st).
Lemma prepend w n e a (b:bool) x : 0<w -> 32<=n<2^32 -> 0<=x<2^32 ->
  E e = value w (if b then 2^w-1 else 0) ->
  E a = value n (prefix n b x) ->
  E (join (w+n) n e a) = value (w+n) (prefix (w+n) b x).
Proof.
  intros W N X A B. rewrite (join_value d st w n e a _ _ W ltac:(lia) A B).
  assert (P:0<2^w) by (apply Z.pow_pos_nonneg;lia).
  assert (Q:2^32<=2^n) by (apply Z.pow_le_mono_r;lia).
  destruct b; unfold prefix; rewrite parts_add by lia; try rewrite Z.pow_add_r by lia; f_equal;ring.
Qed.
Lemma extended e a b x : 0<=x<2^32 -> E e = value 1 (Z.b2z b) ->
  E a = value 32 x -> E (extend e a) = value 64 (prefix 64 b x).
Proof.
  intros X A B.
  pose proof (Pack.evaluate_join d st 1 _ _ _ _ ltac:(lia) A A) as P.
  pose proof (Pack.evaluate_join d st 2 _ _ _ _ ltac:(lia) P P) as Q.
  pose proof (Pack.evaluate_join d st 4 _ _ _ _ ltac:(lia) Q Q) as R.
  pose proof (Pack.evaluate_join d st 8 _ _ _ _ ltac:(lia) R R) as S.
  unfold extend.
  apply (prepend 1 63);try lia;[destruct b;exact A|].
  apply (prepend 16 47);try lia;[destruct b;exact S|].
  apply (prepend 8 39);try lia;[destruct b;exact R|].
  apply (prepend 4 35);try lia;[destruct b;exact Q|].
  apply (prepend 2 33);try lia;[destruct b;exact P|].
  apply (prepend 1 32);try lia;[destruct b;exact A|].
  destruct b;exact B.
Qed.
Lemma product l e a f b c x y :
  drives l 64 (mul e a f b) ->
  Select.good d st 32 a x -> Select.good d st 32 b y ->
  E e = value 1 (Z.b2z (HumaMul.s1 c && Z.testbit x 31)) ->
  E f = value 1 (Z.b2z (HumaMul.s2 c && Z.testbit y 31)) ->
  rd d st (id l) = value 64 (HumaMul.product c x y mod 2^64).
Proof.
  intros T [X A] [Y B] U V.
  pose proof (extended _ _ _ _ X U A) as P. pose proof (extended _ _ _ _ Y V B) as Q.
  apply (Frame.compute _ _ H _ _ _ _ _ _ T).
  unfold mul,Select.sign,ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite P,Q.
  set (p:=prefix 64 _ x). set (q:=prefix 64 _ y).
  change (value 64 (Z.land ((signExtend 64
      ((signExtend 64 (p mod 2^64) * signExtend 64 (q mod 2^64)) mod 2^64)) mod 2^64)
     (Z.ones 64)) = value 64 (HumaMul.product c x y mod 2^64)).
  rewrite HumaMul.se_mod,Z.land_ones,!Z.mod_mod by lia.
  unfold p,q,HumaMul.product. rewrite Z.mul_mod by lia. rewrite !mod_operand by assumption.
  rewrite <- Z.mul_mod by lia. reflexivity.
Qed.
End Run.
End ExMulProduct.
