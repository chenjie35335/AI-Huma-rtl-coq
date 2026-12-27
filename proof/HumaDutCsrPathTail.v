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
From Huma Require Import HumaDutCsrNormalSkip HumaDutCsrPathSkip HumaDutCsrPathSkip0
  HumaDutCsrPathSkip1 HumaDutCsrPathSkip2 HumaDutCsrPathSkip3.
Module CsrPathTail.
Lemma middle : CsrPathSkip.through 69289 72277 66702 69689.
Proof.
  intros d st z l H V Y N.
  destruct (CsrPathSkip3.through50 d st z l H V Y N) as [Y1 N1].
  destruct (CsrPathSkip3.through40 d st z l H V Y1 N1) as [Y2 N2].
  destruct (CsrPathSkip3.through30 d st z l H V Y2 N2) as [Y3 N3].
  destruct (CsrPathSkip3.through20 d st z l H V Y3 N3) as [Y4 N4].
  destruct (CsrPathSkip3.through10 d st z l H V Y4 N4) as [Y5 N5].
  destruct (CsrPathSkip3.through0 d st z l H V Y5 N5) as [Y6 N6].
  destruct (CsrPathSkip2.through50 d st z l H V Y6 N6) as [Y7 N7].
  destruct (CsrPathSkip2.through40 d st z l H V Y7 N7) as [Y8 N8].
  destruct (CsrPathSkip2.through30 d st z l H V Y8 N8) as [Y9 N9].
  destruct (CsrPathSkip2.through20 d st z l H V Y9 N9) as [Y10 N10].
  destruct (CsrPathSkip2.through10 d st z l H V Y10 N10) as [Y11 N11].
  destruct (CsrPathSkip2.through0 d st z l H V Y11 N11) as [Y12 N12].
  destruct (CsrPathSkip1.through50 d st z l H V Y12 N12) as [Y13 N13].
  destruct (CsrPathSkip1.through40 d st z l H V Y13 N13) as [Y14 N14].
  destruct (CsrPathSkip1.through30 d st z l H V Y14 N14) as [Y15 N15].
  destruct (CsrPathSkip1.through20 d st z l H V Y15 N15) as [Y16 N16].
  destruct (CsrPathSkip1.through10 d st z l H V Y16 N16) as [Y17 N17].
  destruct (CsrPathSkip1.through0 d st z l H V Y17 N17) as [Y18 N18].
  destruct (CsrPathSkip0.through50 d st z l H V Y18 N18) as [Y19 N19].
  destruct (CsrPathSkip0.through40 d st z l H V Y19 N19) as [Y20 N20].
  destruct (CsrPathSkip0.through30 d st z l H V Y20 N20) as [Y21 N21].
  destruct (CsrPathSkip0.through20 d st z l H V Y21 N21) as [Y22 N22].
  destruct (CsrPathSkip0.through10 d st z l H V Y22 N22) as [Y23 N23].
  exact (CsrPathSkip0.through0 d st z l H V Y23 N23).
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.

Lemma tail : word st 216475=836 ->
  word st 69289=word st 232774 /\ word st 72277=2730.
Proof.
 intro E. pose proof (middle d st (word st 232774) 2730 H ltac:(lia)) as U.
 assert (Y2:good d st 32 (node 66676) (word st 66676)) by
   exact (PhysicalPc.get d st H 66676 32 517 144 ltac:(vm_compute;auto)).
 assert (N2:good d st 32 (node 69663) (word st 69663)) by
   exact (PhysicalPc.get d st H 69663 32 517 145 ltac:(vm_compute;auto)).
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

 rewrite E in Y4,N4. destruct (U Y4 N4) as [X Y].
 exact (conj (CsrWrite.same _ _ _ _ X) (CsrWrite.same _ _ _ _ Y)).
Qed.
End Circuit.
End CsrPathTail.
