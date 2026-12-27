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
From Huma Require Import HumaDutCsrNormalSkip.
From Huma Require Import HumaDutCsrPathSkip HumaDutResultCheck HumaDutCsrNormalSkip0 HumaDutCsrNormalSkip1 HumaDutCsrNormalSkip2 HumaDutCsrNormalSkip3.
From Huma Require Import HumaDutCsrPathMachineSkip HumaDutCsrNormalReadHead.
Module CsrPathMachineTail.
Import Bus.
Definition machine a := In a [768;769;772;773;3860].
Definition pin a:=if 768=?a then 232778 else if 769=?a then 232775 else if 772=?a then 232773 else if 773=?a then 232780 else 232771.
Definition bits a:=if 768=?a then 8264170 else if 769=?a then 3288334335 else if 772=?a then 2730 else if 773=?a then 4294967293 else 4294967295.
Lemma lower d st : observed d st -> let a:=word st 216475 in machine a ->
 good d st 32 (node 66702) (word st (pin a)) /\ good d st 32 (node 69689) (bits a).
Proof.
 intros H a K.
 pose proof (PhysicalPc.get _ _ H 66573 32 501 865 ltac:(vm_compute;auto)) as YB.
 pose proof (PhysicalPc.get _ _ H 69546 32 501 866 ltac:(vm_compute;auto)) as NB.
 pose proof (CsrNormalSkip.select d st 219218 491 138 3860 H ltac:(vm_compute;reflexivity) ltac:(lia)) as SH.
 pose proof (mux d st H 66576 502 642 32 219218 (node 232771) (node 66573) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) SH (PhysicalPc.get _ _ H 232771 32 846 805 ltac:(vm_compute;auto)) YB) as YH.
 assert (LH:good d st 32 (RV.lit 32 4294967295) 4294967295) by (split;[lia|reflexivity]).
 pose proof (mux d st H 69559 502 643 32 219218 (RV.lit 32 4294967295) (node 69546) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) SH LH NB) as NH.
 pose proof (CsrNormalSkip.select d st 219216 491 137 3861 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S0.
 assert (L0:good d st 32 (RV.lit 32 0) 0) by (split;[lia|reflexivity]).
 pose proof (mux d st H 66585 503 602 32 219216 (RV.lit 32 0) (node 66576) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S0 L0 YH) as Y0.
 pose proof (mux d st H 69572 503 603 32 219216 (RV.lit 32 4294967295) (node 69559) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S0 LH NH) as N0.
 pose proof (CsrNormalSkip.select d st 219208 491 136 768 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S1.
 pose proof (mux d st H 66598 504 349 32 219208 (node 232778) (node 66585) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S1 (PhysicalPc.get _ _ H 232778 32 846 812 ltac:(vm_compute;auto)) Y0) as Y1.
 assert (L1:good d st 32 (RV.lit 32 8264170) 8264170) by (split;[lia|reflexivity]).
 pose proof (mux d st H 69585 504 350 32 219208 (RV.lit 32 8264170) (node 69572) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S1 L1 N0) as N1.
 pose proof (CsrNormalSkip.select d st 219199 491 135 769 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S2.
 pose proof (mux d st H 66611 504 716 32 219199 (node 232775) (node 66598) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S2 (PhysicalPc.get _ _ H 232775 32 846 809 ltac:(vm_compute;auto)) Y1) as Y2.
 assert (L2:good d st 32 (RV.lit 32 3288334335) 3288334335) by (split;[lia|reflexivity]).
 pose proof (mux d st H 69598 504 717 32 219199 (RV.lit 32 3288334335) (node 69585) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S2 L2 N1) as N2.
 pose proof (CsrNormalSkip.select d st 219194 491 134 772 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S3.
 pose proof (mux d st H 66624 506 50 32 219194 (node 232773) (node 66611) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S3 (PhysicalPc.get _ _ H 232773 32 846 807 ltac:(vm_compute;auto)) Y2) as Y3.
 assert (L3:good d st 32 (RV.lit 32 2730) 2730) by (split;[lia|reflexivity]).
 pose proof (mux d st H 69611 506 51 32 219194 (RV.lit 32 2730) (node 69598) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S3 L3 N2) as N3.
 pose proof (CsrNormalSkip.select d st 219187 491 133 773 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S4.
 pose proof (mux d st H 66637 508 674 32 219187 (node 232780) (node 66624) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S4 (PhysicalPc.get _ _ H 232780 32 846 814 ltac:(vm_compute;auto)) Y3) as Y4.
 assert (L4:good d st 32 (RV.lit 32 4294967293) 4294967293) by (split;[lia|reflexivity]).
 pose proof (mux d st H 69624 508 675 32 219187 (RV.lit 32 4294967293) (node 69611) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S4 L4 N3) as N4.
 pose proof (CsrNormalSkip.select d st 219180 491 132 832 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S5.
 pose proof (mux d st H 66650 511 34 32 219180 (node 232777) (node 66637) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S5 (PhysicalPc.get _ _ H 232777 32 846 811 ltac:(vm_compute;auto)) Y4) as Y5.
 assert (L5:good d st 32 (RV.lit 32 4294967295) 4294967295) by (split;[lia|reflexivity]).
 pose proof (mux d st H 69637 511 35 32 219180 (RV.lit 32 4294967295) (node 69624) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S5 L5 N4) as N5.
 pose proof (CsrNormalSkip.select d st 219175 491 131 833 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S6.
 pose proof (mux d st H 66663 513 117 32 219175 (node 232770) (node 66650) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S6 (PhysicalPc.get _ _ H 232770 32 846 804 ltac:(vm_compute;auto)) Y5) as Y6.
 assert (L6:good d st 32 (RV.lit 32 4294967292) 4294967292) by (split;[lia|reflexivity]).
 pose proof (mux d st H 69650 513 118 32 219175 (RV.lit 32 4294967292) (node 69637) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S6 L6 N5) as N6.
 pose proof (CsrNormalSkip.select d st 219171 491 130 834 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S7.
 pose proof (mux d st H 66676 517 144 32 219171 (node 232768) (node 66663) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S7 (PhysicalPc.get _ _ H 232768 32 846 802 ltac:(vm_compute;auto)) Y6) as Y7.
 assert (L7:good d st 32 (RV.lit 32 4294967295) 4294967295) by (split;[lia|reflexivity]).
 pose proof (mux d st H 69663 517 145 32 219171 (RV.lit 32 4294967295) (node 69650) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S7 L7 N6) as N7.
 pose proof (CsrNormalSkip.select d st 219160 491 129 836 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S8.
 pose proof (mux d st H 66689 518 1011 32 219160 (node 232774) (node 66676) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S8 (PhysicalPc.get _ _ H 232774 32 846 808 ltac:(vm_compute;auto)) Y7) as Y8.
 assert (L8:good d st 32 (RV.lit 32 2730) 2730) by (split;[lia|reflexivity]).
 pose proof (mux d st H 69676 518 1012 32 219160 (RV.lit 32 2730) (node 69663) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S8 L8 N7) as N8.
 pose proof (CsrNormalSkip.select d st 219155 491 128 835 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S9.
 pose proof (mux d st H 66702 521 124 32 219155 (node 232779) (node 66689) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S9 (PhysicalPc.get _ _ H 232779 32 846 813 ltac:(vm_compute;auto)) Y8) as Y9.
 assert (L9:good d st 32 (RV.lit 32 4294967295) 4294967295) by (split;[lia|reflexivity]).
 pose proof (mux d st H 69689 521 125 32 219155 (RV.lit 32 4294967295) (node 69676) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S9 L9 N8) as N9.
 fold a in Y9,N9. destruct K as [K|[K|[K|[K|[K|[]]]]]];rewrite <-K in Y9,N9 |- *;exact (conj Y9 N9).
Qed.
Lemma route d st : observed d st -> let a:=word st 216475 in machine a ->
 CsrNormalReadHead.raw st=word st (pin a) /\ CsrNormalReadHead.mask st=bits a.
Proof.
 intros H a K. destruct (lower _ _ H K) as [Y N].
 assert (V:a<=773 \/ a=3860) by (destruct K as [K|[K|[K|[K|[K|[]]]]]];lia).
 destruct (CsrPathMachineSkip.all _ _ _ _ H V Y N) as [G W].
 pose proof (CsrWrite.same _ _ _ _ G) as B. pose proof (CsrWrite.same _ _ _ _ W) as C.
 unfold CsrNormalReadHead.raw,CsrNormalReadHead.mask. fold a in B,C |- *.
 destruct K as [K|[K|[K|[K|[K|[]]]]]];rewrite <-K in B,C |- *;exact (conj B C).
Qed.
End CsrPathMachineTail.
