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
From Huma Require Import HumaDutCsrNormalBuffer HumaDutCsrNormalSlotMux
  HumaDutCsrNormalSlotFields HumaDutCsrNormalRequest HumaDutInput.
Module CsrNormalSlotGate.
Import CsrNormalSlotMux CsrNormalSlotFields.
Definition occupied st := flag st 236702.
Definition latch st ex := lines st ex /\
  word ex 236238 = if load st then incoming st 26 12 else word st 236238.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma live : flag st 52768 = true -> occupied st = true.
Proof.
  pose proof (CsrIrq.land _ _ H 52765 295 38 236702 53168 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 236702 849 730 ltac:(vm_compute;auto))
    (tap_bit _ _ H 53168 288 67 ltac:(vm_compute;auto))) as X.
  pose proof (CsrIrq.land _ _ H 52768 296 94 52765 52767 _ _ ltac:(vm_compute;reflexivity)
    X (tap_bit _ _ H 52767 110 376 ltac:(vm_compute;auto))) as Y.
  rewrite (ReadRoute.bit_value _ _ _ _ Y),!andb_true_iff. unfold occupied. tauto.
Qed.
Lemma next a ex b :
  observed a st -> DutEdge.updates a st ex -> PhysicalGuard.read d st 2 b ->
  occupied ex = true ->
  b=true /\ (load st=true \/ occupied st=true) /\ latch st ex.
Proof.
  intros J U R Q.
  pose proof (tap_bit _ _ H 52777 509 441 ltac:(vm_compute;auto)) as L.
  pose proof (tap_bit _ _ H 52768 296 94 ltac:(vm_compute;auto)) as Y.
  pose proof (CsrIrq.land _ _ H 52779 356 151 52768 52778 _ _ ltac:(vm_compute;reflexivity)
    Y (tap_bit _ _ H 52778 355 260 ltac:(vm_compute;auto))) as P.
  pose proof (CsrIrq.lor _ _ H 52780 511 481 52779 52777 _ _ ltac:(vm_compute;reflexivity) P L) as V.
  assert (T:good d st 1 (node 52780)
    (Z.b2z (flag st 52768 && flag st 52778 || load st))).
  { split;[destruct (flag st 52768 && flag st 52778 || load st);cbn;lia|exact V]. }
  assert (Z0:good d st 1 (RV.lit 1 0) 0) by (split;[lia|reflexivity]).
  pose proof (mux _ _ H 329599 513 552 1 2 (node 52780) (RV.lit 1 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) R T Z0) as X.
  pose proof (CsrNormalBuffer.sample d st H a ex 236702 1 329599 849 730 513 552 _ J U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) X) as W.
  unfold occupied,flag in Q. rewrite W in Q.
  destruct b;[split;[reflexivity|]|discriminate Q].
  split.
  - destruct (load st) eqn:D;[left;reflexivity|right].
    apply live. destruct (flag st 52768);[reflexivity|discriminate Q].
  - split;[exact (CsrNormalSlotFields.result d st a ex H J U R)|].
    pose proof (good_tap _ _ H 12 (Tap 16304 165 (Some 26) 395 28)
      ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as I.
    pose proof (mux _ _ H 53183 511 482 12 52777
      (tap_expr 12 (Tap 16304 165 (Some 26) 395 28)) (node 236238) _ _ _
      ltac:(vm_compute;reflexivity) ltac:(lia) L I
      (PhysicalPc.get _ _ H 236238 12 849 266 ltac:(vm_compute;auto))) as D.
    assert (Z12:good d st 12 (RV.lit 12 0) 0) by (split;[lia|reflexivity]).
    pose proof (mux _ _ H 328901 513 553 12 2 (node 53183) (RV.lit 12 0) _ _ _
      ltac:(vm_compute;reflexivity) ltac:(lia) R D Z12) as B.
    exact (CsrNormalBuffer.sample d st H a ex 236238 12 328901 849 266 513 553 _ J U
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) B).
Qed.
End Circuit.
End CsrNormalSlotGate.
