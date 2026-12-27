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

From Huma Require Import HumaDutMatchFtq.
Import MatchFtq.
Module WalkIq.

Definition array := Eval vm_compute in
  match row_at cells 58 149 with
  | Some (RV.Eqn _ _ _ _ (VExprBinOp VBinBAnd (VExprCast _ (VExprBinOp VBinShr e _)) _)) =>
    reify (bank 846) (bank 847) e
  | _ => Leaf 0 0 end.
Lemma registers : ok array.
Proof. vm_compute. reflexivity. Qed.
Lemma total : size array = 7152.
Proof. vm_compute. reflexivity. Qed.
Definition port k := VExprBinOp VBinShr (expr array) (VExprBinOp VBinMul (low k 4) (RV.num 447)).
Definition start q := (15-q)*447.
Definition item st q := Z.shiftr (pack st array mod 2^7152) (start q) mod 2^447.
Definition base q := nth (Z.to_nat q)
  [234374;234493;234510;234527;234544;234561;234578;234595;
   234612;234629;234391;234408;234425;234442;234459;234476] 0.
Definition field_at q o delta w :=
  match at_offset array (o + start q) with
  | Some (k,n) => (k =? base q + delta) && (n =? w)
  | None => false end.
Lemma field_value st q o delta w n :
  0 <= q < 16 -> field_at q o delta w = true -> 0 < n <= w -> 0 <= o /\ o+n <= 447 ->
  bitSlice (item st q) o (o+n) = word st (base q + delta) mod 2^n.
Proof.
  intros Q F N O. unfold field_at in F.
  destruct (at_offset array (o + start q)) as [[k u]|] eqn:E;[|discriminate].
  rewrite andb_true_iff,!Z.eqb_eq in F. destruct F as [-> ->].
  destruct (leaf_bits st _ _ _ _ registers E) as [A [B R]]. rewrite total in B.
  rewrite bitSlice_alt by lia. unfold bitSlice', item.
  replace (o+n-o) with n by lia. rewrite <- Z.shiftr_div_pow2 by lia.
  apply Z.bits_inj. intro j. destruct (Z_lt_ge_dec j 0).
  - now rewrite !Z.testbit_neg_r by lia.
  - destruct (Z_lt_ge_dec j n).
    + rewrite !Z.mod_pow2_bits_low by lia. rewrite Z.shiftr_spec by lia.
      rewrite Z.mod_pow2_bits_low,Z.shiftr_spec,Z.mod_pow2_bits_low by lia.
      rewrite <- (R j ltac:(lia)). f_equal. lia.
    + now rewrite !Z.mod_pow2_bits_high by lia.
Qed.
End WalkIq.
