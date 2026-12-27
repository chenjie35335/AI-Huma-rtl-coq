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
From Huma Require Import HumaDutCsrNormalData HumaDutCsrNormalPort HumaDutInput.
Module CsrNormalBuffer.
Import CsrNormalPort.
Definition valid old := flag old 235497.
Definition issue old := flag old 53420.
Definition clear old := flag old 57258.
Definition func old := word old 236685.
Definition op old := bitSlice (func old) 0 2.
Definition src old := if flag old 236698 then word old 236687 else word old 236697.
Definition idx old := word old 53425.
Definition payload old st :=
  ctrl st = op old /\ operand st = src old /\ word st 235494 = idx old.
Definition hold old st :=
  ctrl st = ctrl old /\ operand st = operand old /\ word st 235494 = word old 235494.
Section Circuit.
Variables d old:State.
Hypothesis H:observed d old.
Local Notation G := (good d old).
Lemma data : G 32 (node 53426) (src old).
Proof.
  exact (mux d old H 53426 7 600 32 236698 (node 236687) (node 236697) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 236698 849 726 ltac:(vm_compute;auto))
    (PhysicalPc.get _ _ H 236687 32 849 715 ltac:(vm_compute;auto))
    (PhysicalPc.get _ _ H 236697 32 849 725 ltac:(vm_compute;auto))).
Qed.
Lemma sample d' next k w x p n q r y :
  observed d' old -> DutEdge.updates d' old next ->
  row_at cells p n = Some (EdgeRetire.register k w x) ->
  located q r x w -> 0 < w ->
  G w (node x) y -> word next k = y.
Proof.
  intros H' U T L W [_ Y]. unfold word.
  rewrite (EdgeRetire.capture _ _ _ _ _ _ _ _ _ _ H' U T L W).
  rewrite <- (proj1 (typed _ _ H _ _ _ _ L)).
  change (rd d old x = value w y) in Y. now rewrite Y.
Qed.
Lemma path d' next b : observed d' old -> DutEdge.updates d' old next -> PhysicalGuard.read d old 2 b ->
  valid next = true -> b = true /\
  (if issue old then payload old next else valid old = true /\ hold old next).
Proof.
  intros H' U R V.
  pose proof (tap_bit _ _ H 53420 296 936 ltac:(vm_compute;auto)) as W.
  pose proof (tap_bit _ _ H 57258 306 231 ltac:(vm_compute;auto)) as C.
  pose proof (tap_bit _ _ H 235497 848 856 ltac:(vm_compute;auto)) as A.
  assert (P : G 1 (node 57259) (Z.b2z (issue old || valid old))).
  { split;[destruct (issue old || valid old);cbn;lia|].
    exact (gate_or d old H 57259 301 174 53420 235497 _ _ ltac:(vm_compute;reflexivity) W A). }
  assert (Z0:G 1 (RV.lit 1 0) 0) by (split;[lia|reflexivity]).
  pose proof (mux d old H 57260 309 19 1 57258 (RV.lit 1 0) (node 57259) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) C Z0 P) as T.
  pose proof (mux d old H 323817 315 312 1 2 (node 57260) (RV.lit 1 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) R T Z0) as D.
  unfold valid,flag in V. rewrite (sample d' next 235497 1 323817 848 856 315 312 _ H' U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) D) in V.
  destruct b;[split;[reflexivity|]|discriminate V].
  assert (N : G 2 (tap_expr 2 (Tap 236685 3 (Some 0) 849 713)) (op old)) by
    exact (good_tap d old H 2 (Tap 236685 3 (Some 0) 849 713) ltac:(lia)
      ltac:(vm_compute;repeat constructor;discriminate)).
  assert (Z2:G 2 (RV.lit 2 0) 0) by (split;[lia|reflexivity]).
  pose proof (mux d old H 57257 301 173 2 53420 (tap_expr 2 (Tap 236685 3 (Some 0) 849 713)) (node 235495) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) W N
    (PhysicalPc.get _ _ H 235495 2 848 854 ltac:(vm_compute;auto))) as Q2.
  pose proof (mux d old H 323814 304 338 2 2 (node 57257) (RV.lit 2 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) R Q2 Z2) as X2.
  pose proof (sample d' next 235495 2 323814 848 854 304 338 _ H' U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) X2) as Y2.
  assert (Z32:G 32 (RV.lit 32 0) 0) by (split;[lia|reflexivity]).
  pose proof (mux d old H 57256 301 172 32 53420 (node 53426) (node 235496) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) W data
    (PhysicalPc.get _ _ H 235496 32 848 855 ltac:(vm_compute;auto))) as Q32.
  pose proof (mux d old H 323815 304 337 32 2 (node 57256) (RV.lit 32 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) R Q32 Z32) as X32.
  pose proof (sample d' next 235496 32 323815 848 855 304 337 _ H' U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) X32) as Y32.
  assert (Z12:G 12 (RV.lit 12 0) 0) by (split;[lia|reflexivity]).
  pose proof (mux d old H 57255 301 201 12 53420 (node 53425) (node 235494) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) W (PhysicalPc.get _ _ H 53425 12 296 938 ltac:(vm_compute;auto))
    (PhysicalPc.get _ _ H 235494 12 848 853 ltac:(vm_compute;auto))) as Q12.
  pose proof (mux d old H 323816 304 360 12 2 (node 57255) (RV.lit 12 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) R Q12 Z12) as X12.
  pose proof (sample d' next 235494 12 323816 848 853 304 360 _ H' U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) X12) as Y12.
  unfold issue in *. destruct (flag old 53420).
  - exact (conj Y2 (conj Y32 Y12)).
  - split;[|exact (conj Y2 (conj Y32 Y12))].
    destruct (flag old 57258),(valid old);try reflexivity;discriminate V.
Qed.
End Circuit.
End CsrNormalBuffer.
