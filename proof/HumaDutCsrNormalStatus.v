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
Module CsrNormalStatus.
Definition trap_data :=
  join 32 8 (join 24 3 (join 21 2 (StatusRef.s 13 19) (node 76439))
    (join 3 1 (StatusRef.s 9 2) (node 76453)))
    (join 8 4 (join 4 2 (join 2 1 (node 76466) (StatusRef.s 6 1))
                        (join 2 1 (node 76479) (StatusRef.s 4 1)))
              (join 4 2 (join 2 1 (node 76492) (StatusRef.s 2 1))
                        (join 2 1 (node 76505) (StatusRef.s 0 1)))).
Definition trap_value st := let x := word st 232778 in
  StatusBits.layout x (word st 76439) (word st 76453) (word st 76466)
    (word st 76479) (word st 76492) (word st 76505).
Definition restore st :=
  if 0x30200073 =? word st 209152 then word st 74179
  else if 0x10200073 =? word st 209152 then word st 73386 else word st 232778.
Definition candidate st :=
  if clears_i st then word st 79801 else if modifies st 24691 then word st 79709
  else if writes_i st then word st 79623 else if modifies st 12403 then word st 79548
  else if modifies st 8307 then word st 79458 else if writes st then word st 79380
  else restore st.
Definition result st := if flag st 209125 then candidate st else word st 232778.
Section Circuit.
Variables d st : State.
Hypothesis H : observed d st.
Lemma tdata : good d st 32 trap_data (trap_value st).
Proof.
  assert (G : forall i n, 0<=i -> 0<n -> i+n<=32 ->
    good d st n (StatusRef.s i n) (StatusBits.field (word st 232778) i n)).
  { intros i n. apply (StatusBits.slice_good _ _ H _ _ _ 846 812 ltac:(vm_compute;auto)). }
  unfold trap_value,StatusBits.layout,trap_data. split;[apply (StatusBits.bound _ _ 24 8);lia|].
  repeat match goal with
  | |- ev _ _ _ = value _ (parts _ _ ?w ?n) =>
      refine (join_value d st w n _ _ _ _ ltac:(lia) ltac:(lia) _ _)
  | |- ev _ _ _ = value _ (StatusBits.field _ ?i ?n) =>
      exact (proj2 (G i n ltac:(lia) ltac:(lia) ltac:(lia)))
  | |- ev _ _ _ = value ?w (word st ?k) =>
      first [exact (proj2 (PhysicalPc.get d st H k w 835 673 ltac:(vm_compute;auto)))
            |exact (proj2 (PhysicalPc.get d st H k w 835 674 ltac:(vm_compute;auto)))
            |exact (proj2 (PhysicalPc.get d st H k w 835 675 ltac:(vm_compute;auto)))
            |exact (proj2 (PhysicalPc.get d st H k w 835 676 ltac:(vm_compute;auto)))
            |exact (proj2 (PhysicalPc.get d st H k w 835 677 ltac:(vm_compute;auto)))
            |exact (proj2 (PhysicalPc.get d st H k w 835 678 ltac:(vm_compute;auto)))]
  end.
Qed.
Lemma update : good d st 32 (node 79861) (result st).
Proof.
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
  pose proof (PhysicalPc.get _ _ H 79380 32 827 265 ltac:(vm_compute;auto)) as X79380.
  pose proof (PhysicalPc.get _ _ H 79458 32 827 851 ltac:(vm_compute;auto)) as X79458.
  pose proof (PhysicalPc.get _ _ H 79548 32 828 432 ltac:(vm_compute;auto)) as X79548.
  pose proof (PhysicalPc.get _ _ H 79623 32 829 852 ltac:(vm_compute;auto)) as X79623.
  pose proof (PhysicalPc.get _ _ H 79709 32 832 144 ltac:(vm_compute;auto)) as X79709.
  pose proof (PhysicalPc.get _ _ H 79801 32 833 374 ltac:(vm_compute;auto)) as X79801.
  pose proof (mux32 d st H 217 145 73439 209487 (node 73386) (node 232778) _ _ _
    ltac:(vm_compute;reflexivity) X209487 X73386 X232778) as X73439.
  pose proof (mux32 d st H 246 99 74245 209472 (node 74179) (node 73439) _ _ _
    ltac:(vm_compute;reflexivity) X209472 X74179 X73439) as X74245.
  pose proof (mux32 d st H 827 404 79393 223308 (node 79380) (node 74245) _ _ _
    ltac:(vm_compute;reflexivity) X223308 X79380 X74245) as X79393.
  pose proof (mux32 d st H 827 541 79406 96088 (node 79393) (node 74245) _ _ _
    ltac:(vm_compute;reflexivity) X96088 X79393 X74245) as X79406.
  pose proof (mux32 d st H 827 645 79419 209438 (node 79406) (node 74245) _ _ _
    ltac:(vm_compute;reflexivity) X209438 X79406 X74245) as X79419.
  rewrite combine2 in X79419.
  pose proof (mux32 d st H 827 954 79471 223308 (node 79458) (node 79419) _ _ _
    ltac:(vm_compute;reflexivity) X223308 X79458 X79419) as X79471.
  pose proof (mux32 d st H 828 17 79484 90726 (node 79471) (node 79419) _ _ _
    ltac:(vm_compute;reflexivity) X90726 X79471 X79419) as X79484.
  pose proof (mux32 d st H 828 121 79497 98697 (node 79484) (node 79419) _ _ _
    ltac:(vm_compute;reflexivity) X98697 X79484 X79419) as X79497.
  pose proof (mux32 d st H 828 225 79510 209427 (node 79497) (node 79419) _ _ _
    ltac:(vm_compute;reflexivity) X209427 X79497 X79419) as X79510.
  rewrite combine3 in X79510.
  pose proof (mux32 d st H 828 537 79561 223308 (node 79548) (node 79510) _ _ _
    ltac:(vm_compute;reflexivity) X223308 X79548 X79510) as X79561.
  pose proof (mux32 d st H 828 647 79574 90726 (node 79561) (node 79510) _ _ _
    ltac:(vm_compute;reflexivity) X90726 X79561 X79510) as X79574.
  pose proof (mux32 d st H 828 756 79587 98697 (node 79574) (node 79510) _ _ _
    ltac:(vm_compute;reflexivity) X98697 X79574 X79510) as X79587.
  pose proof (mux32 d st H 828 867 79600 209426 (node 79587) (node 79510) _ _ _
    ltac:(vm_compute;reflexivity) X209426 X79587 X79510) as X79600.
  rewrite combine3 in X79600.
  pose proof (mux32 d st H 830 327 79636 223308 (node 79623) (node 79600) _ _ _
    ltac:(vm_compute;reflexivity) X223308 X79623 X79600) as X79636.
  pose proof (mux32 d st H 830 807 79657 223394 (node 79600) (node 79636) _ _ _
    ltac:(vm_compute;reflexivity) X223394 X79600 X79636) as X79657.
  pose proof (mux32 d st H 831 88 79671 209413 (node 79657) (node 79600) _ _ _
    ltac:(vm_compute;reflexivity) X209413 X79657 X79600) as X79671.
  rewrite alternate2 in X79671.
  pose proof (mux32 d st H 832 282 79722 223308 (node 79709) (node 79671) _ _ _
    ltac:(vm_compute;reflexivity) X223308 X79709 X79671) as X79722.
  pose proof (mux32 d st H 832 416 79735 90726 (node 79722) (node 79671) _ _ _
    ltac:(vm_compute;reflexivity) X90726 X79722 X79671) as X79735.
  pose proof (mux32 d st H 833 30 79748 98697 (node 79735) (node 79671) _ _ _
    ltac:(vm_compute;reflexivity) X98697 X79735 X79671) as X79748.
  pose proof (mux32 d st H 833 158 79761 209404 (node 79748) (node 79671) _ _ _
    ltac:(vm_compute;reflexivity) X209404 X79748 X79671) as X79761.
  rewrite combine3 in X79761.
  pose proof (mux32 d st H 834 36 79814 223308 (node 79801) (node 79761) _ _ _
    ltac:(vm_compute;reflexivity) X223308 X79801 X79761) as X79814.
  pose proof (mux32 d st H 834 141 79831 90726 (node 79814) (node 79761) _ _ _
    ltac:(vm_compute;reflexivity) X90726 X79814 X79761) as X79831.
  pose proof (mux32 d st H 834 502 79852 223326 (node 79761) (node 79831) _ _ _
    ltac:(vm_compute;reflexivity) X223326 X79761 X79831) as X79852.
  pose proof (mux32 d st H 835 208 79856 209402 (node 79852) (node 79761) _ _ _
    ltac:(vm_compute;reflexivity) X209402 X79852 X79761) as X79856.
  rewrite alternate3 in X79856.
  pose proof (mux32 d st H 835 636 79861 209125 (node 79856) (node 232778) _ _ _
    ltac:(vm_compute;reflexivity) X209125 X79856 X232778) as X79861.
  exact X79861.
Qed.
Lemma reference : PhysicalGuard.active st -> flag st 208728 = false -> flag st 99521 = false ->
  DutTrace.signal st 100484 32 (result st).
Proof.
  intros [A _] I E.
  pose proof (tap_bit d st H 99521 831 429 ltac:(vm_compute;auto)) as X. rewrite E in X.
  pose proof (tap_bit d st H 208728 160 14 ltac:(vm_compute;auto)) as Y. rewrite I in Y.
  pose proof (mux32 d st H 836 197 79880 99521 trap_data (node 79861) _ _ _
    ltac:(vm_compute;reflexivity) X tdata update) as W.
  pose proof (mux32 d st H 836 694 79893 104581 (node 79880) (node 232778) true _ _
    ltac:(vm_compute;reflexivity) (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) A)
    W (PhysicalPc.get _ _ H 232778 32 846 812 ltac:(vm_compute;auto))) as B.
  destruct (mux32 d st H 837 283 100484 208728 StatusRef.expr (node 79893) _ _ _
    ltac:(vm_compute;reflexivity) Y (StatusRef.data d st H) B) as [R V].
  split;[exact R|]. rewrite <- (proj1 (typed _ _ H 837 283 100484 32 ltac:(vm_compute;auto))). exact V.
Qed.
End Circuit.
End CsrNormalStatus.
