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
From Huma Require Import HumaDutCsrNormalSkip HumaDutCsrNormalSkip0
  HumaDutCsrNormalSkip1 HumaDutCsrNormalSkip2 HumaDutCsrNormalSkip3.
Module CsrNormalReadTail.
Lemma middle : CsrNormalSkip.through 69289 72277 66702 69689.
Proof.
  intros d st z l H V Y N.
  destruct (CsrNormalSkip3.through50 d st z l H V Y N) as [Y1 N1].
  destruct (CsrNormalSkip3.through40 d st z l H V Y1 N1) as [Y2 N2].
  destruct (CsrNormalSkip3.through30 d st z l H V Y2 N2) as [Y3 N3].
  destruct (CsrNormalSkip3.through20 d st z l H V Y3 N3) as [Y4 N4].
  destruct (CsrNormalSkip3.through10 d st z l H V Y4 N4) as [Y5 N5].
  destruct (CsrNormalSkip3.through0 d st z l H V Y5 N5) as [Y6 N6].
  destruct (CsrNormalSkip2.through50 d st z l H V Y6 N6) as [Y7 N7].
  destruct (CsrNormalSkip2.through40 d st z l H V Y7 N7) as [Y8 N8].
  destruct (CsrNormalSkip2.through30 d st z l H V Y8 N8) as [Y9 N9].
  destruct (CsrNormalSkip2.through20 d st z l H V Y9 N9) as [Y10 N10].
  destruct (CsrNormalSkip2.through10 d st z l H V Y10 N10) as [Y11 N11].
  destruct (CsrNormalSkip2.through0 d st z l H V Y11 N11) as [Y12 N12].
  destruct (CsrNormalSkip1.through50 d st z l H V Y12 N12) as [Y13 N13].
  destruct (CsrNormalSkip1.through40 d st z l H V Y13 N13) as [Y14 N14].
  destruct (CsrNormalSkip1.through30 d st z l H V Y14 N14) as [Y15 N15].
  destruct (CsrNormalSkip1.through20 d st z l H V Y15 N15) as [Y16 N16].
  destruct (CsrNormalSkip1.through10 d st z l H V Y16 N16) as [Y17 N17].
  destruct (CsrNormalSkip1.through0 d st z l H V Y17 N17) as [Y18 N18].
  destruct (CsrNormalSkip0.through50 d st z l H V Y18 N18) as [Y19 N19].
  destruct (CsrNormalSkip0.through40 d st z l H V Y19 N19) as [Y20 N20].
  destruct (CsrNormalSkip0.through30 d st z l H V Y20 N20) as [Y21 N21].
  destruct (CsrNormalSkip0.through20 d st z l H V Y21 N21) as [Y22 N22].
  destruct (CsrNormalSkip0.through10 d st z l H V Y22 N22) as [Y23 N23].
  exact (CsrNormalSkip0.through0 d st z l H V Y23 N23).
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Definition machine :=
  if 835 =? word st 216475 then word st 232779 else
  if 834 =? word st 216475 then word st 232768 else
  if 833 =? word st 216475 then word st 232770 else word st 232777.
Definition mask := if 833 =? word st 216475 then 4294967292 else 4294967295.
Lemma tail : 832<=word st 216475<=835 ->
  good d st 32 (node 69289) machine /\ good d st 32 (node 72277) mask.
Proof.
  intro V. pose proof (middle d st machine mask H V) as U.
  assert (B:good d st 32 (node 66637) (word st 66637)) by
    exact (PhysicalPc.get _ _ H 66637 32 508 674 ltac:(vm_compute;auto)).
  assert (C:good d st 32 (node 69624) (word st 69624)) by
    exact (PhysicalPc.get _ _ H 69624 32 508 675 ltac:(vm_compute;auto)).
  pose proof (CsrNormalSkip.select d st 219180 491 132 832 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S0.
  pose proof (mux d st H 66650 511 34 32 219180 (node 232777) (node 66637) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S0 (PhysicalPc.get _ _ H 232777 32 846 811 ltac:(vm_compute;auto)) B) as Y0.
  assert (L0:good d st 32 (RV.lit 32 4294967295) 4294967295) by (split;[lia|reflexivity]).
  pose proof (mux d st H 69637 511 35 32 219180 (RV.lit 32 4294967295) (node 69624) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S0 L0 C) as N0.
  pose proof (CsrNormalSkip.select d st 219175 491 131 833 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S1.
  pose proof (mux d st H 66663 513 117 32 219175 (node 232770) (node 66650) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S1 (PhysicalPc.get _ _ H 232770 32 846 804 ltac:(vm_compute;auto)) Y0) as Y1.
  assert (L1:good d st 32 (RV.lit 32 4294967292) 4294967292) by (split;[lia|reflexivity]).
  pose proof (mux d st H 69650 513 118 32 219175 (RV.lit 32 4294967292) (node 69637) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S1 L1 N0) as N1.
  pose proof (CsrNormalSkip.select d st 219171 491 130 834 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S2.
  pose proof (mux d st H 66676 517 144 32 219171 (node 232768) (node 66663) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S2 (PhysicalPc.get _ _ H 232768 32 846 802 ltac:(vm_compute;auto)) Y1) as Y2.
  assert (L2:good d st 32 (RV.lit 32 4294967295) 4294967295) by (split;[lia|reflexivity]).
  pose proof (mux d st H 69663 517 145 32 219171 (RV.lit 32 4294967295) (node 69650) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S2 L2 N1) as N2.
  pose proof (CsrNormalSkip.select d st 219160 491 129 836 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S3.
  pose proof (mux d st H 66689 518 1011 32 219160 (node 232774) (node 66676) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S3 (PhysicalPc.get _ _ H 232774 32 846 808 ltac:(vm_compute;auto)) Y2) as Y3.
  assert (L3:good d st 32 (RV.lit 32 2730) 2730) by (split;[lia|reflexivity]).
  pose proof (mux d st H 69676 518 1012 32 219160 (RV.lit 32 2730) (node 69663) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S3 L3 N2) as N3.
  pose proof (CsrNormalSkip.select d st 219155 491 128 835 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S4.
  pose proof (mux d st H 66702 521 124 32 219155 (node 232779) (node 66689) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S4 (PhysicalPc.get _ _ H 232779 32 846 813 ltac:(vm_compute;auto)) Y3) as Y4.
  assert (L4:good d st 32 (RV.lit 32 4294967295) 4294967295) by (split;[lia|reflexivity]).
  pose proof (mux d st H 69689 521 125 32 219155 (RV.lit 32 4294967295) (node 69676) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S4 L4 N3) as N4.
  unfold machine,mask in U |- *.
  assert (word st 216475=832 \/ word st 216475=833 \/ word st 216475=834 \/ word st 216475=835)
    as [X|[X|[X|X]]] by lia;rewrite X in Y4,N4,U |- *;exact (U Y4 N4).
Qed.
End Circuit.
End CsrNormalReadTail.
