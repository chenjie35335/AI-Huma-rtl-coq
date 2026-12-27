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
From Huma Require Import HumaDutExMulProduct HumaDutExMulCore HumaDutExMulWinner HumaDutStatusBits.
From Huma Require HumaMul.
Module ExMulChecker.
Import StatusBits ExMulProduct.
Definition x := L 215200 826 228.
Definition y := L 215215 826 229.
Definition U := L 53558 826 353.
Definition Sg := L 55066 826 354.
Definition M := L 56715 826 355.
Definition unsigned l := join 64 32 (RV.lit 32 0) (op l).
Definition extend65 e a :=
  let t:=double 1 e in let u:=double 2 t in let v:=double 4 u in
  join 65 63 t (join 63 47 (double 8 v) (join 47 39 v
    (join 39 35 u (join 35 33 t (join 33 32 e a))))).
Definition mixed := VExprBinOp VBinMul (Select.sign (extend65 (ExMulCore.msb x) (op x)))
  (Select.sign (join 65 32 (RV.lit 33 0) (op y))).
Lemma signed65 z : 0<=z<2^32 ->
  signExtend 65 (prefix 65 (Z.testbit z 31) z mod 2^65) mod 2^65 = signExtend 32 z mod 2^65.
Proof.
  intro X. change (0<=z<4294967296) in X.
  rewrite HumaMul.se_mod,Z.mod_mod by lia.
  change (signExtend 32 z) with (HumaMul.operand true z).
  rewrite <- (HumaMul.operand_correct z true X),andb_true_l.
  destruct (Z.testbit z 31); unfold prefix,signExtend;cbn [Z.b2z].
  - change ((36893488143124135936+z) mod 36893488147419103232 =
      ((4294967296+z+4294967296) mod 8589934592-4294967296) mod 36893488147419103232).
    replace (4294967296+z+4294967296) with (z+1*8589934592) by ring.
    rewrite Z.mod_add,(Z.mod_small z 8589934592) by lia.
    replace (36893488143124135936+z) with (z-4294967296+1*36893488147419103232) by ring.
    rewrite Z.mod_add by lia. reflexivity.
  - change (z mod 36893488147419103232 =
      ((z+4294967296) mod 8589934592-4294967296) mod 36893488147419103232).
    rewrite (Z.mod_small (z+4294967296) 8589934592) by lia.
    now rewrite Z.add_simpl_r.
Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation E := (ev d st).
Local Notation a := (word st 215200).
Local Notation b := (word st 215215).
Lemma X : Select.good d st 32 (op x) a.
Proof. exact (PhysicalPc.get _ _ H 215200 32 826 228 ltac:(vm_compute;auto)). Qed.
Lemma Y : Select.good d st 32 (op y) b.
Proof. exact (PhysicalPc.get _ _ H 215215 32 826 229 ltac:(vm_compute;auto)). Qed.
Lemma signed_product : word st 55066 = HumaMul.product HumaMul.MULH a b mod 2^64.
Proof.
  pose proof (product _ _ H Sg (ExMulCore.msb x) (op x) (ExMulCore.msb y) (op y) HumaMul.MULH a b
    ltac:(vm_compute;reflexivity) X Y
    (ExMulCore.sign_bit _ _ H x ltac:(vm_compute;auto))
    (ExMulCore.sign_bit _ _ H y ltac:(vm_compute;auto))) as Q.
  rewrite (proj1 (typed _ _ H 826 354 (id Sg) 64 ltac:(vm_compute;auto))) in Q.
  cbn [id Sg] in Q. unfold word at 1. rewrite Q. reflexivity.
Qed.
Lemma zero_extend l w z : 0<w -> Select.good d st 32 (op l) z ->
  E (join (w+32) 32 (RV.lit w 0) (op l)) = value (w+32) z.
Proof.
  intros W [V Q].
  pose proof (join_value d st w 32 (RV.lit w 0) (op l) 0 z W ltac:(lia) eq_refl Q) as G.
  assert (O:0<2^w) by (apply Z.pow_pos_nonneg;lia). rewrite parts_add in G by lia.
  rewrite Z.mul_0_l,Z.add_0_l in G. exact G.
Qed.
Lemma unsigned_product : word st 53558 = (a*b) mod 2^64.
Proof.
  assert (T:drives U 64 (VExprBinOp VBinMul (unsigned x) (unsigned y))) by (vm_compute;reflexivity).
  assert (A:E (unsigned x) = value 64 a) by exact (zero_extend _ 32 _ ltac:(lia) X).
  assert (B:E (unsigned y) = value 64 b) by exact (zero_extend _ 32 _ ltac:(lia) Y).
  assert (P:rd d st 53558 = value 64 (a*b mod 2^64)).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ T).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite A,B.
    change (value 64 (Z.land ((((a mod 2^64)*(b mod 2^64)) mod 2^64) mod 2^64) (Z.ones 64)) =
      value 64 (a*b mod 2^64)).
    rewrite Z.land_ones,!Z.mod_mod,<-Z.mul_mod by lia. reflexivity. }
  rewrite (proj1 (typed _ _ H 826 353 53558 64 ltac:(vm_compute;auto))) in P.
  unfold word at 1. rewrite P. reflexivity.
Qed.
Lemma extended65 e f s z : 0<=z<2^32 -> E e = value 1 (Z.b2z s) ->
  E f = value 32 z -> E (extend65 e f) = value 65 (prefix 65 s z).
Proof.
  intros V A B.
  pose proof (Pack.evaluate_join d st 1 _ _ _ _ ltac:(lia) A A) as P.
  pose proof (Pack.evaluate_join d st 2 _ _ _ _ ltac:(lia) P P) as Q.
  pose proof (Pack.evaluate_join d st 4 _ _ _ _ ltac:(lia) Q Q) as R.
  pose proof (Pack.evaluate_join d st 8 _ _ _ _ ltac:(lia) R R) as S.
  unfold extend65.
  apply (prepend d st 2 63);try lia;[destruct s;exact P|].
  apply (prepend d st 16 47);try lia;[destruct s;exact S|].
  apply (prepend d st 8 39);try lia;[destruct s;exact R|].
  apply (prepend d st 4 35);try lia;[destruct s;exact Q|].
  apply (prepend d st 2 33);try lia;[destruct s;exact P|].
  apply (prepend d st 1 32);try lia;[destruct s;exact A|].
  destruct s;exact B.
Qed.
Lemma mixed_product : word st 56715 = HumaMul.product HumaMul.MULHSU a b mod 2^65.
Proof.
  assert (T:drives M 65 mixed) by (vm_compute;reflexivity).
  pose proof (extended65 (ExMulCore.msb x) (op x) (Z.testbit a 31) a (proj1 X)
      (ExMulCore.sign_bit _ _ H x ltac:(vm_compute;auto)) (proj2 X)) as A.
  assert (B:E (join 65 32 (RV.lit 33 0) (op y)) = value 65 b) by
    exact (zero_extend _ 33 _ ltac:(lia) Y).
  assert (P:rd d st 56715 = value 65 ((signExtend 32 a*b) mod 2^65)).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ T).
    unfold mixed,Select.sign,ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite A,B.
    set (p:=prefix 65 _ a).
    change (value 65 (Z.land ((signExtend 65
        ((signExtend 65 (p mod 2^65) * signExtend 65 (b mod 2^65)) mod 2^65)) mod 2^65)
       (Z.ones 65)) = value 65 ((signExtend 32 a*b) mod 2^65)).
    rewrite HumaMul.se_mod,Z.land_ones,!Z.mod_mod by lia.
    unfold p. rewrite Z.mul_mod by lia. rewrite signed65 by exact (proj1 X).
    rewrite HumaMul.se_mod,Z.mod_mod,<-Z.mul_mod by lia. reflexivity. }
  rewrite (proj1 (typed _ _ H 826 355 56715 65 ltac:(vm_compute;auto))) in P.
  unfold word at 1. rewrite P. reflexivity.
Qed.
End Run.
End ExMulChecker.
