From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
Module PtwVpn.
Definition vpn st := word st 177465.
Definition root st := word st 177470.
Definition offset := VExprBinOp VBinMul (sign (RV.num 10))
   (sign (join 32 1 (RV.lit 31 0) (node 271569))).
Definition negOffset := RV.resize 32 (VExprBinOp VBinSub (RV.num 0) (node 177471)).
Definition shift e := VExprCond
  (VExprPriSelectConstRange (node 177471) (RV.num 31) (RV.num 31))
  (VExprBinOp VBinShl e
    (VExprCond (VExprBinOp VBinLt negOffset (RV.num 20)) negOffset (RV.num 20)))
  (VExprBinOp VBinShr e (node 177471)).
Definition slice := VExprBinOp VBinBOr (shift (node 177465))
  (VExprBinOp VBinBAnd
    (VExprUniOp VUniNeg (RV.resize 10 (shift (RV.cast 20 (RV.lit 20 (2^20-1))))))
    (node 364258)).
Section Address.
Variables d st : State.
Hypothesis H : observed d st.
Hypothesis zero : word st 271569 = 0.
Lemma fixed : rd d st 177471 = value 32 0.
Proof.
  pose proof (proj2 (PhysicalPc.get _ _ H 271569 1 874 317 ltac:(vm_compute;auto))) as V.
  rewrite zero in V. apply (compute _ _ H 177471 32 15 263 offset _ ltac:(vm_compute;reflexivity)).
  unfold ev,RV.resize,RV.cast,offset,sign,join,node. unfold RV.cast. cbn [evalExpr].
  unfold rd in V. rewrite V. reflexivity.
Qed.
Lemma low_vpn z : rd d st 364258 = value 10 z ->
  good d st 10 (node 177472) (vpn st mod 2^10).
Proof.
  intro Z0.
  destruct (PhysicalPc.get _ _ H 177465 20 808 519 ltac:(vm_compute;auto)) as [W V].
  fold (vpn st) in W,V.
  pose proof fixed as O.
  assert (R: 0<=vpn st mod 2^10<2^10) by (apply Z.mod_pos_bound;lia).
  split;[exact R|].
  apply (compute _ _ H 177472 10 808 805 slice _ ltac:(vm_compute;reflexivity)).
  unfold ev,slice,shift,negOffset,node,RV.resize,RV.cast. cbn [evalExpr].
  unfold rd in V,O,Z0. rewrite V,O,Z0.
  change (Sret (HMapBits (szBAnd (Build_SZ
    ((Z.lor (((Z.shiftr (vpn st mod 2^20) 0) mod 2^20) mod 2^20)
      ((Z.land 0 ((z mod 2^10) mod 2^10) mod 2^10) mod 2^20)) mod 2^10)
      10 false) (Build_SZ (2^10 - 1) 10 false))) = value 10 (vpn st mod 2^10)).
  rewrite Z.land_0_l, !Z.mod_0_l, Z.lor_0_r, Z.shiftr_0_r by lia.
  rewrite !(Z.mod_small _ _ W), (Pack.mask 10 _ ltac:(lia) R). reflexivity.
Qed.
End Address.

Lemma pack30 a b : 0<=a<2^20 -> 0<=b<2^10 -> parts a b 20 10 = a*1024+b.
Proof.
  intros A B. unfold parts. rewrite (Z.mod_small _ _ A), (Z.mod_small _ _ B).
  rewrite or_to_plus;[rewrite Z.shiftl_mul_pow2 by lia;reflexivity|].
  apply Z.bits_inj. intro i. rewrite Z.land_spec,Z.bits_0.
  destruct (Z_lt_ge_dec i 10).
  - rewrite Z.shiftl_spec_low by lia. reflexivity.
  - assert (Y:Z.testbit b i=false).
    { rewrite <-(Z.mod_small b _ B). apply Z.mod_pow2_bits_high. lia. }
    rewrite Y. apply andb_false_r.
Qed.
Lemma append d st e f a b : good d st 20 e a -> good d st 10 f b ->
  good d st 30 (join 30 10 e f) (a*1024+b).
Proof.
  intros [A X] [B Y]. split; [lia|]. rewrite <-pack30 by assumption.
  exact (join_value d st 20 10 e f a b ltac:(lia) ltac:(lia) X Y).
Qed.

Lemma top_word d st : observed d st ->
  good d st 30 (join 30 10 (node 177470) (tap_expr 10 (Tap 177465 20 (Some 10) 808 519)))
    (root st*1024+vpn st/1024).
Proof.
  intro H. apply append.
  - exact (PhysicalPc.get _ _ H 177470 20 808 520 ltac:(vm_compute;auto)).
  - pose proof (good_tap _ _ H 10 (Tap 177465 20 (Some 10) 808 519)
      ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as V.
    change (pick st 10 (Tap 177465 20 (Some 10) 808 519))
      with (bitSlice (vpn st) 10 20) in V. rewrite bitSlice_alt in V by lia.
    unfold bitSlice' in V.
    pose proof (proj1 (PhysicalPc.get _ _ H 177465 20 808 519 ltac:(vm_compute;auto))) as W.
    fold (vpn st) in W. rewrite Z.mod_small in V by (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
    exact V.
Qed.
End PtwVpn.
