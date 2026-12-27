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
From Huma Require Import HumaDutCsrNormalReadView HumaDutCsrNormalReadResult
  HumaDutCsrNormalRead HumaDutCsrNormalReadSelect HumaDutCsrNormalBitMatch
  HumaDutCsrNormalAligned HumaDutCsrNormalPort HumaDutCsrNormalData.
Module CsrNormalReadBits.
Import CsrNormalBitMatch CsrNormalReadResult CsrNormalReadSelect.
Definition observed_bit st i := reads (CsrNormalAligned.mode st) i (CsrNormalAligned.selected st).
Definition visible st a q :=
  a=321 -> observed_bit st 1 = true -> Z.testbit q 1 = false.
Lemma retain_high q i : 2<=i -> Z.testbit (clear q) i = Z.testbit q i.
Proof.
  intro I. unfold clear. change 4 with (2^2).
  rewrite <- Z.shiftl_mul_pow2,<- Z.shiftr_div_pow2,Z.shiftl_spec,Z.shiftr_spec by lia.
  now replace (i-2+2) with i by lia.
Qed.
Lemma high_mask q m i n : 0<=n<=i -> i<32 -> m=2^32-2^n ->
  Z.testbit (Z.land q m) i = Z.testbit q i.
Proof.
  intros B I ->. rewrite Z.land_spec.
  replace (2^32-2^n) with (Z.shiftl (Z.ones (32-n)) n).
  - rewrite Z.shiftl_spec,Z.ones_spec_low by lia. apply andb_true_r.
  - rewrite Z.shiftl_mul_pow2,Z.ones_equiv by lia.
    change ((2^(32-n)-1)*2^n=2^32-2^n).
    rewrite Z.mul_sub_distr_r,<- Z.pow_add_r by lia. replace (32-n+n) with 32 by lia. lia.
Qed.
Lemma keep st a q : visible st a q ->
  forall i, low a<=i<32 -> observed_bit st i = true ->
  Z.testbit q i = Z.testbit (view st a q) i.
Proof.
  unfold low,view,epc,bits,visible. intros V i I O. symmetry.
  destruct (Z.eqb_spec a 833) as [->|M].
  - destruct (flag st 72518);[apply retain_high;lia|apply (high_mask _ _ _ 2);lia].
  - rewrite (proj2 (Z.eqb_neq 833 a) ltac:(lia)).
    destruct (Z.eqb_spec a 321) as [->|S].
    + destruct (flag st 72518);[|apply (high_mask _ _ _ 1);lia].
      destruct (Z.eq_dec i 1) as [->|D];[|apply retain_high;lia].
      rewrite (V eq_refl O). unfold clear. change 4 with (2^2).
      change (Z.testbit (q/4*2^2) 1=false). rewrite <- (Z.shiftl_mul_pow2 (q/4) 2),Z.shiftl_spec_low by lia. reflexivity.
    + rewrite (proj2 (Z.eqb_neq 321 a) ltac:(lia)). apply (high_mask _ _ _ 0);lia.
Qed.
Definition fits st c :=
  let q := word st (pre (cs c)) in
  let y := CsrNormalBitMatch.drive (CsrNormalAligned.mode st) (CsrNormalAligned.selected st) q in
  (addr c = 833 -> y mod 4 = q mod 4) /\
  (addr c = 321 -> y mod 2 = 0) /\
  visible st (addr c) q.
Theorem sufficient start env s k c :
  DutTrace.legal start env s (S k) ->
  let old := fst (s k) in let st := fst (s (S k)) in
  CsrNormalRead.shared c -> CsrReadonly.write old (addr c) = true ->
  enabled st (addr c) = true ->
  rv32 st -> fits st c -> consistent old st c.
Proof.
  intros L old st S W E M (F & G & V).
  destruct (DutEdge.at_edge _ _ _ _ L) as [a [H U]].
  destruct (Frame.at_edge _ _ _ _ L) as [d J].
  pose proof (CsrNormalRead.dut a old st H U c S W) as P.
  pose proof (CsrNormalReadView.actual d st J c S M E) as R.
  unfold consistent,low_bits,read_bits. rewrite <- P,R. split;[exact (conj F G)|].
  exact (keep _ _ _ V).
Qed.
End CsrNormalReadBits.
