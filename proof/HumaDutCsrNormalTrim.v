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
From Huma Require Import HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrEvent
  HumaDutCsrSlots0 HumaDutCsrExact HumaDutCsrAlias HumaDutCsrReadonly
  HumaDutCsrWrite HumaDutCsrIrq HumaDutCsrStep HumaDutEdge.
Import CsrRoute PhysicalEvent.
From Huma Require Import HumaDutCsr HumaDutCsrCommands HumaDutLoadCore HumaDutLoadDecode
  HumaDutCsrSlots1 HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4.
Import LoadLogic CsrCommands.
From Huma Require Import HumaDutBankRef HumaDutBankPins HumaDutEdgeRetire.
Import BankRef BankPins CsrWrite.
From Huma Require Import HumaDutBankDut HumaDutCsrPrecise HumaCsrBank HumaCsr.
Import PhysicalCsr.
Local Open Scope Z_scope.
From Huma Require Import HumaDutBankStep HumaDutCsrRead HumaDutCsrPins HumaDutLoadHistory
  HumaDutLoadFetch HumaDutRobFlags HumaDutReadRoute.
From Huma Require HumaEmbed.
From Huma Require Import HumaDutBankRead HumaDutTrapLogic HumaDutTrapAgreement HumaDutTrapPriority
  HumaDutTrapCases HumaDutLdEnable HumaDutInterrupt HumaDutRetire.
From Huma Require Import HumaDutGrant HumaDutTransactions HumaDutPc HumaDutModeDut HumaDutCsrCause.
Import Transactions.
From Huma Require Import HumaDutCsrNormalStep HumaDutCsrNormalDut HumaDutCsrNormalAlias
  HumaDutCsrNormalInject HumaDutCsrNormalMasks HumaDutModeEvent HumaDutSeqDecode
  HumaDutStatusRef HumaDutStatusBits.
From Huma Require Import HumaDutCsrNormalData HumaDutCsrNormalEpc HumaDutCsrNormalRef.
Module CsrNormalTrim.
Import CsrNormalEpc.
Lemma shape k q x : 0<k<=2 -> 0<=x<2^32 ->
  retain k q x = x / 2^k * 2^k + q mod 2^k.
Proof.
  intros K X. assert (P:0<2^k) by (apply Z.pow_pos_nonneg;lia).
  assert (Q:0<2^(32-k)) by (apply Z.pow_pos_nonneg;lia).
  assert (A:0<=x/2^k<2^(32-k)).
  { split;[apply Z.div_pos;lia|]. apply Z.div_lt_upper_bound;[lia|].
    rewrite <- Z.pow_add_r by lia. now replace (k+(32-k)) with 32 by lia. }
  unfold retain,part,StatusBits.field,parts. rewrite !bitSlice_alt by lia. unfold bitSlice'.
  replace (k+(32-k)-k) with (32-k) by lia. rewrite Z.add_0_l,Z.sub_0_r,Z.pow_0_r,Z.div_1_r.
  rewrite !Zmod_0_l,!Z.mod_mod,(Z.mod_small _ _ A),Z.shiftl_0_l,Z.lor_0_l,Z.lor_0_r,Z.lor_comm by lia.
  assert (D : Z.land (Z.shiftl (x / 2^k) k) (q mod 2^k) = 0).
  { apply Z.bits_inj'. intros i I. rewrite Z.land_spec,Z.bits_0.
    destruct (Z.lt_ge_cases i k).
    - rewrite Z.shiftl_spec_low by lia. reflexivity.
    - rewrite Z.mod_pow2_bits_high by lia. apply andb_false_r. }
  rewrite <- Z.lxor_lor, <- Z.add_nocarry_lxor by exact D. now rewrite Z.shiftl_mul_pow2 by lia.
Qed.
Lemma machine q x : 0<=x<2^32 ->
  (x = retain 2 q x <-> x mod 4 = q mod 4).
Proof.
  intro X. rewrite shape by lia. change (x = x / 4 * 4 + q mod 4 <-> x mod 4 = q mod 4).
  pose proof (Z.div_mod x 4 ltac:(lia)). lia.
Qed.
Lemma supervisor q x : 0<=x<2^32 ->
  (x = CsrNormalRef.trim true (retain 1 q x) <-> x mod 2 = 0).
Proof.
  intro X. rewrite shape by lia.
  change (x=(x / 2 * 2 + q mod 2) / 2 * 2 <-> x mod 2 = 0).
  rewrite Z.div_add_l,(Z.div_small (q mod 2) 2 (Z.mod_pos_bound q 2 ltac:(lia))) by lia.
  pose proof (Z.div_mod x 2 ltac:(lia)). lia.
Qed.
Lemma bounded d st : observed d st -> 0<=CsrNormalData.modify st<2^32.
Proof.
  intro H. rewrite <- (CsrNormalData.plain d st H).
  change (0<=(if clears_i st then word st 72602 else
    if modifies st 24691 then word st 72652 else if writes_i st then word st 210259 else
    if modifies st 12403 then word st 72736 else if modifies st 8307 then word st 72787 else word st 215200)<2^32).
  destruct (clears_i st);[exact (proj1 (PhysicalPc.get _ _ H 72602 32 820 346 ltac:(vm_compute;auto)))|].
  destruct (modifies st 24691);[exact (proj1 (PhysicalPc.get _ _ H 72652 32 820 347 ltac:(vm_compute;auto)))|].
  destruct (writes_i st);[exact (proj1 (CsrCommands.immediate _ _ H))|].
  destruct (modifies st 12403);[exact (proj1 (PhysicalPc.get _ _ H 72736 32 826 441 ltac:(vm_compute;auto)))|].
  destruct (modifies st 8307);[exact (proj1 (PhysicalPc.get _ _ H 72787 32 826 312 ltac:(vm_compute;auto)))|].
  exact (proj1 (PhysicalPc.get _ _ H 215200 32 826 228 ltac:(vm_compute;auto))).
Qed.
End CsrNormalTrim.
