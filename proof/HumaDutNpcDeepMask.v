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
From Huma Require Import HumaDutMatchPort HumaDutPclenBank HumaDutNpc HumaDutMatchFtqRead HumaDutStq.
Import MatchPort PclenBank MatchFtqRead.
From Huma Require Import HumaDutPclenRead HumaDutStqUpdate HumaDutMatchFtqLatch.
From Huma Require Import HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutLoadAddress HumaDutPclenLatch.
Import LoadLogic MatchFtqBus.
Import MatchFtqMask.
From Huma Require Import HumaDutMatchFtqEdge HumaDutPclenMask HumaDutFtqPcBank.
Module NpcDeepMask.
Definition start q := (63-q)*256.
Definition place src := VExprBinOp VBinShl (RV.cast 16384 (op src))
  (VExprBinOp VBinMul (low 177183 6) (RV.num 256)).
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma position : 0<=tail st<64 /\ ev d st (low 177183 6) = value 6 (63-tail st).
Proof.
  destruct PclenMask.cert as (T&I&_).
  destruct (good_tap d st H 6 (Tap 255825 6 None 862 1093) ltac:(lia) (conj T eq_refl)) as [X R].
  change (0<=tail st<64) in X. change (rd d st 255825 = value 6 (tail st)) in R.
  split;[exact X|]. pose proof (compute _ _ H _ _ _ _ _ _ I (MatchFtqMask.inv d st _ X R)) as K.
  exact (proj1 (valid d st 177183 6 (tail st) (or_intror eq_refl) X K)).
Qed.
Definition moved src := Z.shiftl (word st (id src)) (start (tail st)).
Lemma shifted src : atwidth src 256 -> good d st 16384 (place src) (moved src).
Proof.
  intro T. destruct position as [Q A].
  destruct (PhysicalPc.get d st H _ _ _ _ T) as [R B].
  set (x:=word st (id src)) in *.
  unfold moved,start. split.
  - rewrite Z.shiftl_mul_pow2 by lia.
    assert (0<2^((63-tail st)*256)) by (apply Z.pow_pos_nonneg;lia).
    split;[apply Z.mul_nonneg_nonneg;lia|].
    apply Z.lt_le_trans with (m:=2^(256+(63-tail st)*256)).
    + rewrite Z.pow_add_r by lia. apply Z.mul_lt_mono_pos_r;lia.
    + apply Z.pow_le_mono_r;lia.
  - unfold ev,place,RV.cast,op,node in *. cbn [evalExpr sfbits]. rewrite A.
    unfold rd in B. rewrite B.
    change (value 16384 (Z.shiftl ((x mod 2^256) mod 2^16384)
       ((((63-tail st) mod 2^6)*256) mod 2^32)) =
       value 16384 (Z.shiftl x ((63-tail st)*256))).
    rewrite (Z.mod_small (63-tail st) (2^6) ltac:(lia)),(Z.mod_small ((63-tail st)*256) (2^32) ltac:(lia)).
    rewrite (Z.mod_small _ _ R), (Z.mod_small x (2^16384));[reflexivity|].
    split;[lia|]. apply Z.lt_le_trans with (m:=2^256);[exact (proj2 R)|apply Z.pow_le_mono_r;lia].
Qed.
Lemma outside src q i : atwidth src 256 -> 0<=q<64 -> 0<=i<256 -> q<>tail st ->
  Z.testbit (moved src) (i+start q) = false.
Proof.
  intros T Q I X. unfold moved,start.
  destruct (PhysicalPc.get d st H _ _ _ _ T) as [R B].
  destruct (Z_lt_ge_dec q (tail st)).
  - rewrite Z.shiftl_spec by lia. rewrite <- (Z.mod_small _ _ R) at 1.
    rewrite Z.mod_pow2_bits_high by lia. reflexivity.
  - rewrite Z.shiftl_spec_low by lia. reflexivity.
Qed.
End Run.
End NpcDeepMask.
