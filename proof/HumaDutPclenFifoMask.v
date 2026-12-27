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
From Huma Require Import HumaDutStqPack HumaDutLoadCore.
Import StqPack.
From Huma Require Import HumaDutMatchFtqLogic HumaDutMatchFtqEdge.
Import LoadLogic MatchFtqBus.
From Huma Require Import HumaDutArbBus HumaDutStqWrite.
Import ArbBus.
From Huma Require Import HumaDutPclenFifoData.
Import PclenFifoData.
Module PclenFifoMask.
Definition tail st := word st 268337.
Definition inverse := VExprUniOp VUniNeg (RV.resize 4 (join 4 3 (RV.lit 1 0) (node 268337))).
Definition limit := VExprBinOp VBinLt (sign (node 177175)) (RV.cast 4 (sign (RV.lit 1 0))).
Definition gate := VExprBinOp VBinLAnd (node 177176) (node 177177).
Definition ones := VExprCond (node 177178) (RV.lit 1151 (2^1151-1)) (RV.lit 1151 0).
Definition place := VExprBinOp VBinShl (RV.cast 9208 (node 173323))
  (VExprBinOp VBinMul (low 177175 3) (RV.num 1151)).
Lemma cert :
  located 871 1074 268337 3 /\
  row_at cells 15 109 = Some (assignment 177175 4 inverse) /\
  row_at cells 64 58 = Some (assignment 177176 1 (bound 177175 3)) /\
  row_at cells 64 59 = Some (assignment 177177 1 limit) /\
  row_at cells 102 66 = Some (assignment 177178 1 gate) /\
  row_at cells 106 170 = Some (assignment 173323 1151 ones) /\
  row_at cells 110 469 = Some (assignment 173324 9208 place).
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Check.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation E := (ev d st).
Lemma inv x : 0<=x<8 -> rd d st 268337 = value 3 x ->
  E (RV.resize 4 inverse) = value 4 (15-x).
Proof.
  intros X A. unfold ev,inverse,join,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in A. rewrite A.
  assert (K:x=Z.of_nat (Z.to_nat x)) by lia.
  rewrite K. remember (Z.to_nat x) as i. do 8 (destruct i;[reflexivity|]);lia.
Qed.
Lemma negative x : 0<=x<8 -> rd d st 177175 = value 4 (15-x) ->
  E (RV.resize 1 limit) = value 1 1.
Proof.
  intros X A. unfold ev,limit,sign,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in A. rewrite A.
  assert (K:x=Z.of_nat (Z.to_nat x)) by lia.
  rewrite K. remember (Z.to_nat x) as i. do 8 (destruct i;[reflexivity|]);lia.
Qed.
Lemma shifted q : 0<=q<8 ->
  E (low 177175 3) = value 3 (7-q) -> rd d st 173323 = value 1151 (2^1151-1) ->
  good d st 9208 place (Z.shiftl (Z.ones 1151) (ofs q)).
Proof.
  intros Q A B. unfold ofs. split.
  - rewrite Z.ones_equiv,Z.shiftl_mul_pow2 by lia.
    assert (0<2^((7-q)*1151)) by (apply Z.pow_pos_nonneg;lia).
    split;[apply Z.mul_nonneg_nonneg;lia|].
    apply Z.lt_le_trans with (m:=2^(1151+(7-q)*1151)).
    + rewrite Z.pow_add_r by lia. apply Z.mul_lt_mono_pos_r;lia.
    + apply Z.pow_le_mono_r;lia.
  - unfold ev,place,RV.cast,node in *. cbn [evalExpr sfbits]. rewrite A. unfold rd in B. rewrite B.
    change (value 9208 (Z.shiftl ((2^1151-1) mod 2^9208)
       ((((7-q) mod 2^3)*1151) mod 2^32)) =
       value 9208 (Z.shiftl (Z.ones 1151) ((7-q)*1151))).
    rewrite (Z.mod_small (7-q) (2^3) ltac:(lia)),(Z.mod_small ((7-q)*1151) (2^32) ltac:(lia)).
    rewrite (Z.mod_small (2^1151-1) (2^9208));[reflexivity|].
    split;[lia|]. apply Z.lt_le_trans with (m:=2^1151);[lia|apply Z.pow_le_mono_r;lia].
Qed.
Theorem shape : 0<=tail st<8 /\ word st 173324 = Z.shiftl (Z.ones 1151) (ofs (tail st)).
Proof.
  destruct cert as (T&I&A&B&C&D&F).
  destruct (good_tap d st H 3 (Tap 268337 3 None 871 1074) ltac:(lia) (conj T eq_refl)) as [X R].
  change (0<=tail st<8) in X. change (rd d st 268337 = value 3 (tail st)) in R.
  split;[exact X|]. pose proof (compute _ _ H _ _ _ _ _ _ I (inv _ X R)) as K.
  destruct (FtqPcIndex.valid d st 177175 3 (tail st) (or_introl eq_refl) X K) as [L [_ G]].
  pose proof (compute _ _ H _ _ _ _ _ _ A G) as U.
  pose proof (compute _ _ H _ _ _ _ _ _ B (negative _ X K)) as V.
  assert (J:E (RV.resize 1 gate) = value 1 1).
  { unfold ev,gate,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in U,V. rewrite U,V. reflexivity. }
  pose proof (compute _ _ H _ _ _ _ _ _ C J) as Y.
  assert (M:E (RV.resize 1151 ones) = value 1151 (2^1151-1)).
  { unfold ev,ones,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in Y. rewrite Y. vm_compute. reflexivity. }
  pose proof (compute _ _ H _ _ _ _ _ _ D M) as Z.
  exact (same _ _ _ _ _ (wiring _ _ H _ _ _ _ _ _ F ltac:(lia) (shifted _ X L Z))).
Qed.
End Check.
End PclenFifoMask.
