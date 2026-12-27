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
From Huma Require Import HumaDutMatchFtqEdge HumaDutPclenMask HumaDutPclenBus.
Import MatchFtqMask MatchFtqEdge PclenRead PclenLatch PclenBus.
From Huma Require Import HumaDutNpcDeepJalDirection HumaDutNpcDeepJalTarget.
Module NpcDeepJalWriteMask.
Import NpcDeepJalTarget.
Definition ones := VExprCond (node 177186) (RV.lit 32 (2^32-1)) (RV.lit 32 0).
Definition place := VExprBinOp VBinShl (RV.cast 2048 (node 131587))
  (VExprBinOp VBinMul (low 177183 6) (RV.num 32)).
Lemma cert :
  located 862 1093 255825 6 /\
  row_at cells 13 415 = Some (assignment 177183 7 inverse) /\
  row_at cells 57 71 = Some (assignment 177184 1 (bound 177183 6)) /\
  row_at cells 57 72 = Some (assignment 177185 1 limit) /\
  row_at cells 95 591 = Some (assignment 177186 1 gate) /\
  row_at cells 105 132 = Some (assignment 131587 32 ones) /\
  row_at cells 109 923 = Some (assignment 131592 2048 place).
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Check.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation E := (ev d st).
Lemma shifted q : 0<=q<64 ->
  E (low 177183 6) = value 6 (63-q) -> rd d st 131587 = value 32 (2^32-1) ->
  good d st 2048 place (Z.shiftl (Z.ones 32) (start q)).
Proof.
  intros Q A B. unfold start. split.
  - rewrite Z.ones_equiv,Z.shiftl_mul_pow2 by lia.
    assert (0<2^((63-q)*32)) by (apply Z.pow_pos_nonneg;lia).
    split;[apply Z.mul_nonneg_nonneg;lia|].
    apply Z.lt_le_trans with (m:=2^(32+(63-q)*32)).
    + rewrite Z.pow_add_r by lia. apply Z.mul_lt_mono_pos_r;lia.
    + apply Z.pow_le_mono_r;lia.
  - unfold ev,place,RV.cast,node in *. cbn [evalExpr sfbits]. rewrite A. unfold rd in B. rewrite B.
    change (value 2048 (Z.shiftl ((2^32-1) mod 2^2048)
       ((((63-q) mod 2^6)*32) mod 2^32)) =
       value 2048 (Z.shiftl (Z.ones 32) ((63-q)*32))).
    rewrite (Z.mod_small (63-q) (2^6) ltac:(lia)),(Z.mod_small ((63-q)*32) (2^32) ltac:(lia)).
    rewrite (Z.mod_small (2^32-1) (2^2048));[reflexivity|].
    split;[lia|]. apply Z.lt_le_trans with (m:=2^32);[lia|apply Z.pow_le_mono_r;lia].
Qed.
Theorem shape : 0<=tail st<64 /\ word st 131592 = Z.shiftl (Z.ones 32) (start (tail st)).
Proof.
  destruct NpcDeepJalWriteMask.cert as (T&I&A&B&C&D&F).
  destruct (good_tap d st H 6 (Tap 255825 6 None 862 1093) ltac:(lia) (conj T eq_refl)) as [X R].
  change (0<=tail st<64) in X. change (rd d st 255825 = value 6 (tail st)) in R.
  split;[exact X|]. pose proof (compute _ _ H _ _ _ _ _ _ I (MatchFtqMask.inv d st _ X R)) as K.
  destruct (valid d st 177183 6 (tail st) (or_intror eq_refl) X K) as [L [_ G]].
  pose proof (compute _ _ H _ _ _ _ _ _ A G) as U.
  pose proof (compute _ _ H _ _ _ _ _ _ B (negative d st _ X K)) as V.
  assert (J:E (RV.resize 1 gate) = value 1 1).
  { unfold ev,gate,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in U,V. rewrite U,V. reflexivity. }
  pose proof (compute _ _ H _ _ _ _ _ _ C J) as Y.
  assert (M:E (RV.resize 32 ones) = value 32 (2^32-1)).
  { unfold ev,ones,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in Y. rewrite Y. reflexivity. }
  pose proof (compute _ _ H _ _ _ _ _ _ D M) as Z.
  exact (same _ _ _ _ _ (wiring _ _ H _ _ _ _ _ _ F ltac:(lia) (shifted _ X L Z))).
Qed.
End Check.
End NpcDeepJalWriteMask.
