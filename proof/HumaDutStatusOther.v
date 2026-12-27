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
From Huma Require Import HumaDutCsrNormalStatus HumaDutCsrNormalFinal HumaDutLoadAddress.
Module StatusOther.
Import CsrNormalStatus.
Section Gates.
Variables d st:State.
Hypothesis H:observed d st.
Definition assemble a b c := join 32 13 (join 19 18 (node a) (StatusBits.slice b 13 18))
 (join 13 11 (node c) (StatusBits.slice b 0 11)).
Lemma skip k g p n a b c pa na pb nb pc nc prev x :
 row_at cells p n=Some (Bank.mux k g (assemble a b c) (node prev)) ->
 located pa na a 1 -> located pb nb b 32 -> located pc nc c 2 ->
 PhysicalGuard.read d st g false -> good d st 32 (node prev) x ->
 good d st 32 (node k) x.
Proof.
 intros R A B C F X.
 pose proof (PhysicalPc.get d st H a 1 pa na A) as T.
 pose proof (PhysicalPc.get d st H c 2 pc nc C) as U.
 pose proof (good_tap d st H 18 (Tap b 32 (Some 13) pb nb) ltac:(lia)
  ltac:(split;[exact B|cbn;lia])) as P.
 pose proof (good_tap d st H 11 (Tap b 32 (Some 0) pb nb) ltac:(lia)
  ltac:(split;[exact B|cbn;lia])) as Q.
 pose proof (LoadAddress.combine d st 1 18 (node a) _ _ _ ltac:(lia) ltac:(lia) T P) as V.
 pose proof (LoadAddress.combine d st 2 11 (node c) _ _ _ ltac:(lia) ltac:(lia) U Q) as W.
 exact (mux32 d st H _ _ _ _ _ _ _ _ _ R F
   (LoadAddress.combine d st 19 13 _ _ _ _ ltac:(lia) ltac:(lia) V W) X).
Qed.
Lemma idle p n k g a b y x :
 row_at cells p n=Some (Bank.mux k g (node a) (node b)) ->
 PhysicalGuard.read d st g y -> good d st 32 (node a) x -> good d st 32 (node b) x ->
 good d st 32 (node k) x.
Proof.
 intros R T A B. pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R T A B) as U. destruct y;exact U.
Qed.
Theorem outside : word st 216475<>0x300 -> word st 216475<>0x100 ->
 result st=(if flag st 209125 then restore st else word st 232778).
Proof.
 intros M S0. apply Z.eqb_neq in M,S0.
 pose proof (BankRef.choose d st H 79774 491 99 0x300 ltac:(vm_compute;reflexivity) ltac:(lia)) as G.
 pose proof (BankRef.choose d st H 79792 491 100 0x100 ltac:(vm_compute;reflexivity) ltac:(lia)) as F.
 rewrite M in G. rewrite S0 in F.
  destruct (PhysicalPc.get _ _ H 209152 32 197 62 ltac:(vm_compute;auto)) as [D X].
  pose proof (SeqDecode.match32 d st H 209472 198 120 0x30200073 (node 209152) _
    ltac:(vm_compute;reflexivity) X ltac:(lia) D) as X209472.
  pose proof (SeqDecode.match32 d st H 209487 198 121 0x10200073 (node 209152) _
    ltac:(vm_compute;reflexivity) X ltac:(lia) D) as X209487.
  pose proof (tap_bit _ _ H 90726 431 456 ltac:(vm_compute;auto)) as X90726.
  pose proof (tap_bit _ _ H 96088 819 719 ltac:(vm_compute;auto)) as X96088.
  pose proof (tap_bit _ _ H 98697 819 718 ltac:(vm_compute;auto)) as X98697.
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as X208728.
  pose proof (tap_bit _ _ H 209125 191 81 ltac:(vm_compute;auto)) as X209125.
  pose proof (tap_bit _ _ H 223308 819 265 ltac:(vm_compute;auto)) as X223308.
  pose proof (tap_bit _ _ H 223326 819 567 ltac:(vm_compute;auto)) as X223326.
  pose proof (tap_bit _ _ H 223394 819 568 ltac:(vm_compute;auto)) as X223394.
  pose proof (decode_eq _ _ H 209402 198 111 28787 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209402.
  pose proof (decode_eq _ _ H 209404 198 112 24691 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209404.
  pose proof (decode_eq _ _ H 209413 198 113 20595 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209413.
  pose proof (decode_eq _ _ H 209426 198 114 12403 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209426.
  pose proof (decode_eq _ _ H 209427 198 115 8307 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209427.
  pose proof (decode_eq _ _ H 209438 198 116 4211 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209438.
  pose proof (PhysicalPc.get _ _ H 232778 32 846 812 ltac:(vm_compute;auto)) as X232778.
  pose proof (PhysicalPc.get _ _ H 73386 32 108 100 ltac:(vm_compute;auto)) as X73386.
  pose proof (PhysicalPc.get _ _ H 74179 32 221 665 ltac:(vm_compute;auto)) as X74179.
  pose proof (mux32 d st H 217 145 73439 209487 (node 73386) (node 232778) _ _ _
    ltac:(vm_compute;reflexivity) X209487 X73386 X232778) as X73439.
  pose proof (mux32 d st H 246 99 74245 209472 (node 74179) (node 73439) _ _ _
    ltac:(vm_compute;reflexivity) X209472 X74179 X73439) as X74245.
  pose proof (skip 79369 79774 827 123 76426 76192 76389 826 459 826 316 826 824 74245 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) G X74245) as X79369.
  pose proof (skip 79380 79792 827 265 79357 79123 79267 826 463 826 317 826 825 79369 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) F X79369) as X79380.
  pose proof (idle 827 404 79393 223308 79380 74245 _ _ ltac:(vm_compute;reflexivity) X223308 X79380 X74245) as X79393.
  pose proof (idle 827 541 79406 96088 79393 74245 _ _ ltac:(vm_compute;reflexivity) X96088 X79393 X74245) as X79406.
  pose proof (idle 827 645 79419 209438 79406 74245 _ _ ltac:(vm_compute;reflexivity) X209438 X79406 X74245) as X79419.
  pose proof (skip 79441 79774 827 748 79098 78865 79009 826 588 826 445 827 119 79419 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) G X79419) as X79441.
  pose proof (skip 79458 79792 827 851 78839 78607 78750 826 584 826 444 827 118 79441 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) F X79441) as X79458.
  pose proof (idle 827 954 79471 223308 79458 79419 _ _ ltac:(vm_compute;reflexivity) X223308 X79458 X79419) as X79471.
  pose proof (idle 828 17 79484 90726 79471 79419 _ _ ltac:(vm_compute;reflexivity) X90726 X79471 X79419) as X79484.
  pose proof (idle 828 121 79497 98697 79484 79419 _ _ ltac:(vm_compute;reflexivity) X98697 X79484 X79419) as X79497.
  pose proof (idle 828 225 79510 209427 79497 79419 _ _ ltac:(vm_compute;reflexivity) X209427 X79497 X79419) as X79510.
  pose proof (skip 79531 79774 828 328 78582 78349 78493 826 706 826 573 827 261 79510 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) G X79510) as X79531.
  pose proof (skip 79548 79792 828 432 78324 78091 78235 826 702 826 572 827 260 79531 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) F X79531) as X79548.
  pose proof (idle 828 537 79561 223308 79548 79510 _ _ ltac:(vm_compute;reflexivity) X223308 X79548 X79510) as X79561.
  pose proof (idle 828 647 79574 90726 79561 79510 _ _ ltac:(vm_compute;reflexivity) X90726 X79561 X79510) as X79574.
  pose proof (idle 828 756 79587 98697 79574 79510 _ _ ltac:(vm_compute;reflexivity) X98697 X79574 X79510) as X79587.
  pose proof (idle 828 867 79600 209426 79587 79510 _ _ ltac:(vm_compute;reflexivity) X209426 X79587 X79510) as X79600.
  pose proof (skip 79612 79774 829 276 78066 77833 77975 433 648 431 448 444 4 79600 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) G X79600) as X79612.
  pose proof (skip 79623 79792 829 852 77808 77575 77734 433 644 431 447 444 3 79612 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) F X79612) as X79623.
  pose proof (idle 830 327 79636 223308 79623 79600 _ _ ltac:(vm_compute;reflexivity) X223308 X79623 X79600) as X79636.
  pose proof (idle 830 807 79657 223394 79600 79636 _ _ ltac:(vm_compute;reflexivity) X223394 X79600 X79636) as X79657.
  pose proof (idle 831 88 79671 209413 79657 79600 _ _ ltac:(vm_compute;reflexivity) X209413 X79657 X79600) as X79671.
  pose proof (skip 79688 79774 831 364 77550 77317 77476 820 750 820 510 821 228 79671 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) G X79671) as X79688.
  pose proof (skip 79709 79792 832 144 77292 77059 77218 820 746 820 509 821 227 79688 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) F X79688) as X79709.
  pose proof (idle 832 282 79722 223308 79709 79671 _ _ ltac:(vm_compute;reflexivity) X223308 X79709 X79671) as X79722.
  pose proof (idle 832 416 79735 90726 79722 79671 _ _ ltac:(vm_compute;reflexivity) X90726 X79722 X79671) as X79735.
  pose proof (idle 833 30 79748 98697 79735 79671 _ _ ltac:(vm_compute;reflexivity) X98697 X79735 X79671) as X79748.
  pose proof (idle 833 158 79761 209404 79748 79671 _ _ ltac:(vm_compute;reflexivity) X209404 X79748 X79671) as X79761.
  pose proof (skip 79779 79774 833 268 77038 76803 76958 820 740 820 499 821 226 79761 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) G X79761) as X79779.
  pose proof (skip 79801 79792 833 374 76790 76559 76701 820 736 820 498 821 225 79779 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) F X79779) as X79801.
  pose proof (idle 834 36 79814 223308 79801 79761 _ _ ltac:(vm_compute;reflexivity) X223308 X79801 X79761) as X79814.
  pose proof (idle 834 141 79831 90726 79814 79761 _ _ ltac:(vm_compute;reflexivity) X90726 X79814 X79761) as X79831.
  pose proof (idle 834 502 79852 223326 79761 79831 _ _ ltac:(vm_compute;reflexivity) X223326 X79761 X79831) as X79852.
  pose proof (idle 835 208 79856 209402 79852 79761 _ _ ltac:(vm_compute;reflexivity) X209402 X79852 X79761) as X79856.
  pose proof (mux32 d st H 835 636 79861 209125 (node 79856) (node 232778) _ _ _
    ltac:(vm_compute;reflexivity) X209125 X79856 X232778) as W.
  exact (eq_trans (eq_sym (CsrWrite.same _ _ _ _ (CsrNormalStatus.update _ _ H))) (CsrWrite.same _ _ _ _ W)).
Qed.
End Gates.
End StatusOther.
