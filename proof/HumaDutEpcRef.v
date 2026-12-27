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
From Huma Require Import HumaDutGrant HumaDutSqNormal HumaDutSeqTotal HumaDutUpstream
  HumaDutChecker HumaDutPriority HumaDutLdStep HumaDutRobWrite HumaDutWalkTrace
  HumaDutFence HumaDutSafety.
From Huma Require Import HumaDutIrqFront HumaDutFetchValid HumaDutTransactions
  HumaDutWalkBank0 HumaDutWalkBank1 HumaDutWalkBank2 HumaDutReadTrace HumaDutTrapEffects.
From Huma Require Import HumaDutRetirement HumaDutModeStep HumaDutModePolicy HumaDutNoWrite HumaDutRedirectStep HumaDutDirectTrap HumaDutIrqPolicy.
From Huma Require Import HumaDutPc HumaDutModeRef HumaDutModeEvent HumaDutModeDut
  HumaDutIrqTarget HumaDutIrqVector HumaDutIrqExact HumaDutIrqSources HumaDutWbBase.
From Huma Require Import HumaDutCsrCause.
From Huma Require Import HumaDutCauseRef.
From Huma Require Import HumaDutCauseStep HumaDutIrqTval.
From Huma Require Import HumaDutFtqPcRead HumaDutNpcRob HumaDutCapture HumaDutCapture0 HumaDutSlotsBank0 HumaDutInput.
Module EpcRef.
Definition hi := Tap 104617 32 (Some 1) 105 115.
Definition aligned := join 32 1 (tap_expr 31 hi) (RV.lit 1 0).
Definition base x := x/2*2.
Lemma exact x : base x = x <-> x mod 2 = 0.
Proof. unfold base. pose proof (Z.div_mod x 2 ltac:(lia));lia. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma align : good d st 32 aligned (base (word st 104617)).
Proof.
  pose proof (proj1 (PhysicalPc.get _ _ H 104617 32 105 115 ltac:(vm_compute;auto))) as X.
  destruct (good_tap _ _ H 31 hi ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as [B R].
  pose proof (join_value d st 31 1 _ (RV.lit 1 0) _ 0 ltac:(lia) ltac:(lia) R eq_refl) as J.
  unfold parts in J. rewrite (Z.mod_small _ _ B),Z.shiftl_mul_pow2,Z.lor_0_r in J by lia.
  unfold hi in J. cbn [pick offset key] in J. rewrite bitSlice_alt in J by lia. unfold bitSlice' in J.
  change (ev d st aligned = value 32 ((word st 104617/2 mod 2^31)*2)) in J.
  change (0<=word st 104617<4294967296) in X.
  pose proof (Z.div_mod (word st 104617) 2 ltac:(lia)) as W. pose proof (Z.mod_pos_bound (word st 104617) 2 ltac:(lia)) as Y.
  assert (P:0<=word st 104617/2<2^31) by (change (0<=word st 104617/2<2147483648);lia).
  rewrite (Z.mod_small _ _ P) in J. split;[unfold base;change (0<=word st 104617/2*2<4294967296);lia|exact J].
Qed.
Lemma reference : flag st 208728 = true ->
  DutTrace.signal st 100542 32 (if ModeRef.delegate st then word st 232770 else base (word st 104617)) /\
  DutTrace.signal st 100646 32 (if ModeRef.delegate st then base (word st 104617) else word st 232802).
Proof.
  intro A. pose proof (tap_bit d st H 208728 160 14 ltac:(vm_compute;auto)) as I. rewrite A in I.
  pose proof align as code.
  pose proof (CauseRef.choose d st H 224461 27 (node 232770) aligned _ _ ltac:(vm_compute;reflexivity)
    (PhysicalPc.get _ _ H 232770 32 846 804 ltac:(vm_compute;auto)) code) as M.
  pose proof (CauseRef.choose d st H 224452 21 aligned (node 232802) _ _ ltac:(vm_compute;reflexivity)
    code (PhysicalPc.get _ _ H 232802 32 846 836 ltac:(vm_compute;auto))) as S.
  split.
  - destruct (LoadLogic.mux d st H 100542 837 282 32 208728 (node 224461) (node 74120)
      _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) I M
      (PhysicalPc.get _ _ H 74120 32 836 693 ltac:(vm_compute;auto))) as [P V].
    split;[exact P|]. rewrite <- (proj1 (typed _ _ H 837 282 100542 32 ltac:(vm_compute;auto))). exact V.
  - destruct (LoadLogic.mux d st H 100646 837 281 32 208728 (node 224452) (node 73310)
      _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) I S
      (PhysicalPc.get _ _ H 73310 32 836 692 ltac:(vm_compute;auto))) as [P V].
    split;[exact P|]. rewrite <- (proj1 (typed _ _ H 837 281 100646 32 ltac:(vm_compute;auto))). exact V.
Qed.
End Circuit.
End EpcRef.
