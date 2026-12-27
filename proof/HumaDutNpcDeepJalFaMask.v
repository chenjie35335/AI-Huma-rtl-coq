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
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask. Import WalkIqMask.
Module NpcDeepJalFaMask.
Definition start q:=(15-q)*32.
Definition mask st := word st 160247.
Definition tail st := word st 260590.
Definition inverse := VExprUniOp VUniNeg (RV.resize 5 (join 5 4 (RV.lit 1 0) (node 260590))).
Definition limit := VExprBinOp VBinLt (sign (node 160242)) (RV.cast 5 (sign (RV.lit 1 0))).
Definition gate := VExprBinOp VBinLAnd (node 160243) (node 160244).
Definition ones := VExprCond (node 160245) (RV.lit 32 (2^32-1)) (RV.lit 32 0).
Definition place := VExprBinOp VBinShl (RV.cast 512 (node 160246))
  (VExprBinOp VBinMul (low 160242 4) (RV.num 32)).
Lemma cert :
  located 866 27 260590 4 /\
  row_at cells 14 332 = Some (assignment 160242 5 inverse) /\
  row_at cells 58 141 = Some (assignment 160243 1 (bound 160242 4)) /\
  row_at cells 58 142 = Some (assignment 160244 1 limit) /\
  row_at cells 96 212 = Some (assignment 160245 1 gate) /\
  row_at cells 105 687 = Some (assignment 160246 32 ones) /\
  row_at cells 110 173 = Some (assignment 160247 512 place).
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Check.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation E := (ev d st).
Lemma inv x : 0<=x<16 -> rd d st 260590 = value 4 x ->
  E (RV.resize 5 inverse) = value 5 (31-x).
Proof.
  intros X A. unfold ev,inverse,join,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in A. rewrite A.
  assert (K:x=Z.of_nat (Z.to_nat x)) by lia.
  rewrite K. remember (Z.to_nat x) as i. do 16 (destruct i;[reflexivity|]);lia.
Qed.
Lemma negative x : 0<=x<16 -> rd d st 160242 = value 5 (31-x) ->
  E (RV.resize 1 limit) = value 1 1.
Proof.
  intros X A. unfold ev,limit,sign,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in A. rewrite A.
  assert (K:x=Z.of_nat (Z.to_nat x)) by lia.
  rewrite K. remember (Z.to_nat x) as i. do 16 (destruct i;[reflexivity|]);lia.
Qed.
Lemma shifted q : 0<=q<16 ->
  E (low 160242 4) = value 4 (15-q) -> rd d st 160246 = value 32 (2^32-1) ->
  good d st 512 place (Z.shiftl (Z.ones 32) (start q)).
Proof.
  intros Q A B. unfold start. split.
  - rewrite Z.ones_equiv,Z.shiftl_mul_pow2 by lia.
    assert (0<2^((15-q)*32)) by (apply Z.pow_pos_nonneg;lia).
    split;[apply Z.mul_nonneg_nonneg;lia|].
    apply Z.lt_le_trans with (m:=2^(32+(15-q)*32)).
    + rewrite Z.pow_add_r by lia. apply Z.mul_lt_mono_pos_r;lia.
    + apply Z.pow_le_mono_r;lia.
  - unfold ev,place,RV.cast,node in *. cbn [evalExpr sfbits]. rewrite A. unfold rd in B. rewrite B.
    change (value 512 (Z.shiftl ((2^32-1) mod 2^512)
       ((((15-q) mod 2^4)*32) mod 2^32)) =
       value 512 (Z.shiftl (Z.ones 32) ((15-q)*32))).
    rewrite (Z.mod_small (15-q) (2^4) ltac:(lia)),(Z.mod_small ((15-q)*32) (2^32) ltac:(lia)).
    rewrite (Z.mod_small (2^32-1) (2^512));[reflexivity|].
    split;[lia|]. apply Z.lt_le_trans with (m:=2^32);[lia|apply Z.pow_le_mono_r;lia].
Qed.
Theorem shape : 0<=tail st<16 /\ mask st = Z.shiftl (Z.ones 32) (start (tail st)).
Proof.
  destruct cert as (T&I&A&B&C&D&F).
  destruct (good_tap d st H 4 (Tap 260590 4 None 866 27) ltac:(lia) (conj T eq_refl)) as [X R].
  change (0<=tail st<16) in X. change (rd d st 260590 = value 4 (tail st)) in R.
  split;[exact X|]. pose proof (compute _ _ H _ _ _ _ _ _ I (inv _ X R)) as K.
  destruct (valid4 d st 160242 (tail st) X K) as [L [_ G]].
  pose proof (compute _ _ H _ _ _ _ _ _ A G) as U.
  pose proof (compute _ _ H _ _ _ _ _ _ B (negative _ X K)) as V.
  assert (J:E (RV.resize 1 gate) = value 1 1).
  { unfold ev,gate,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in U,V. rewrite U,V. reflexivity. }
  pose proof (compute _ _ H _ _ _ _ _ _ C J) as Y.
  assert (M:E (RV.resize 32 ones) = value 32 (2^32-1)).
  { unfold ev,ones,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in Y. rewrite Y. reflexivity. }
  pose proof (compute _ _ H _ _ _ _ _ _ D M) as Z.
  exact (same _ _ _ _ _ (wiring _ _ H _ _ _ _ _ _ F ltac:(lia) (shifted _ X L Z))).
Qed.
End Check.
End NpcDeepJalFaMask.
