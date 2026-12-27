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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
Import MatchFtq MatchFtqBus.
Module PtwMask.
Definition start q := (63-q)*130.
Definition mask st := word st 177148.
Definition tail st := word st 262124.
Definition inverse := VExprUniOp VUniNeg (RV.resize 7 (join 7 6 (RV.lit 1 0) (node 262124))).
Definition limit := VExprBinOp VBinLt (sign (node 177143)) (RV.cast 7 (sign (RV.lit 1 0))).
Definition gate := VExprBinOp VBinLAnd (node 177144) (node 177145).
Definition ones := VExprCond (node 177146) (RV.lit 130 (2^130-1)) (RV.lit 130 0).
Definition place := VExprBinOp VBinShl (RV.cast 8320 (node 177147))
  (VExprBinOp VBinMul (low 177143 6) (RV.num 130)).
Lemma cert :
  located 867 314 262124 6 /\
  row_at cells 14 183 = Some (assignment 177143 7 inverse) /\
  row_at cells 58 61 = Some (assignment 177144 1 (bound 177143 6)) /\
  row_at cells 58 62 = Some (assignment 177145 1 limit) /\
  row_at cells 96 184 = Some (assignment 177146 1 gate) /\
  row_at cells 105 669 = Some (assignment 177147 130 ones) /\
  row_at cells 110 167 = Some (assignment 177148 8320 place).
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Check.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation E := (ev d st).
Lemma inv x : 0<=x<64 -> rd d st 262124 = value 6 x ->
  E (RV.resize 7 inverse) = value 7 (127-x).
Proof.
  intros X A. unfold ev,inverse,join,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in A. rewrite A.
  assert (K:x=Z.of_nat (Z.to_nat x)) by lia.
  rewrite K. remember (Z.to_nat x) as i. do 64 (destruct i;[reflexivity|]);lia.
Qed.
Lemma negative x : 0<=x<64 -> rd d st 177143 = value 7 (127-x) ->
  E (RV.resize 1 limit) = value 1 1.
Proof.
  intros X A. unfold ev,limit,sign,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in A. rewrite A.
  assert (K:x=Z.of_nat (Z.to_nat x)) by lia.
  rewrite K. remember (Z.to_nat x) as i. do 64 (destruct i;[reflexivity|]);lia.
Qed.
Lemma shifted q : 0<=q<64 ->
  E (low 177143 6) = value 6 (63-q) -> rd d st 177147 = value 130 (2^130-1) ->
  good d st 8320 place (Z.shiftl (Z.ones 130) (start q)).
Proof.
  intros Q A B. unfold start. split.
  - rewrite Z.ones_equiv,Z.shiftl_mul_pow2 by lia.
    assert (0<2^((63-q)*130)) by (apply Z.pow_pos_nonneg;lia).
    split;[apply Z.mul_nonneg_nonneg;lia|].
    apply Z.lt_le_trans with (m:=2^(130+(63-q)*130)).
    + rewrite Z.pow_add_r by lia. apply Z.mul_lt_mono_pos_r;lia.
    + apply Z.pow_le_mono_r;lia.
  - unfold ev,place,RV.cast,node in *. cbn [evalExpr sfbits]. rewrite A. unfold rd in B. rewrite B.
    change (value 8320 (Z.shiftl ((2^130-1) mod 2^8320)
       ((((63-q) mod 2^6)*130) mod 2^32)) =
       value 8320 (Z.shiftl (Z.ones 130) ((63-q)*130))).
    rewrite (Z.mod_small (63-q) (2^6) ltac:(lia)),(Z.mod_small ((63-q)*130) (2^32) ltac:(lia)).
    rewrite (Z.mod_small (2^130-1) (2^8320));[reflexivity|].
    split;[lia|]. apply Z.lt_le_trans with (m:=2^130);[lia|apply Z.pow_le_mono_r;lia].
Qed.
Theorem shape : 0<=tail st<64 /\ mask st = Z.shiftl (Z.ones 130) (start (tail st)).
Proof.
  destruct cert as (T&I&A&B&C&D&F).
  destruct (good_tap d st H 6 (Tap 262124 6 None 867 314) ltac:(lia) (conj T eq_refl)) as [X R].
  change (0<=tail st<64) in X. change (rd d st 262124 = value 6 (tail st)) in R.
  split;[exact X|]. pose proof (compute _ _ H _ _ _ _ _ _ I (inv _ X R)) as K.
  destruct (valid d st 177143 6 (tail st) (or_intror eq_refl) X K) as [L [_ G]].
  pose proof (compute _ _ H _ _ _ _ _ _ A G) as U.
  pose proof (compute _ _ H _ _ _ _ _ _ B (negative _ X K)) as V.
  assert (J:E (RV.resize 1 gate) = value 1 1).
  { unfold ev,gate,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in U,V. rewrite U,V. reflexivity. }
  pose proof (compute _ _ H _ _ _ _ _ _ C J) as Y.
  assert (M:E (RV.resize 130 ones) = value 130 (2^130-1)).
  { unfold ev,ones,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in Y. rewrite Y. reflexivity. }
  pose proof (compute _ _ H _ _ _ _ _ _ D M) as Z.
  exact (same _ _ _ _ _ (wiring _ _ H _ _ _ _ _ _ F ltac:(lia) (shifted _ X L Z))).
Qed.
End Check.
End PtwMask.
