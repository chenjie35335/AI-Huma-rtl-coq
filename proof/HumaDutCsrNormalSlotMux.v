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
From Huma Require Import HumaDutArbBus HumaDutStqWrite HumaDutStqDataReg HumaDutCsrNormalBuffer.
Module CsrNormalSlotMux.
Import ArbBus.
Definition pin k p n w := Wire w (Tap k w None p n).
Definition sub k p n w i m := Wire m (Tap k w (Some i) p n).
Definition fresh := (Cat (Cat (Cat (pin 129207 419 811 32) (pin 129211 416 424 1)) (Cat (pin 129221 416 425 1) (pin 129231 415 30 32))) (Cat (Cat (Cat (sub 16304 395 28 165 158 7) (pin 333944 650 789 32)) (Cat (pin 332044 650 807 32) (Zero 3))) (Cat (Cat (sub 16304 395 28 165 131 6) (sub 16304 395 28 165 125 3)) (Cat (sub 16304 395 28 165 38 82) (sub 16304 395 28 165 0 26))))).
Definition prior := (Cat (Cat (Cat (Cat (pin 236692 849 720 32) (pin 236684 849 712 1)) (Cat (pin 236682 849 710 1) (pin 236683 849 711 32))) (Cat (Cat (Cat (pin 236677 849 705 7) (pin 236697 849 725 32)) (Cat (pin 236699 849 727 32) (pin 236678 849 706 1))) (Cat (Cat (pin 236679 849 707 1) (pin 236680 849 708 1)) (Cat (pin 236681 849 709 6) (pin 236688 849 716 1))))) (Cat (Cat (Cat (Cat (pin 236676 849 704 1) (pin 236695 849 723 1)) (Cat (pin 236696 849 724 1) (pin 236698 849 726 1))) (Cat (Cat (pin 236689 849 717 1) (pin 236685 849 713 3)) (Cat (pin 236686 849 714 7) (pin 236687 849 715 32)))) (Cat (Cat (Cat (pin 236674 849 702 5) (pin 236675 849 703 32)) (Cat (pin 236694 849 722 7) (pin 236701 849 729 6))) (Cat (Cat (pin 236700 849 728 1) (pin 236690 849 718 6)) (Cat (pin 236693 849 721 1) (pin 236691 849 719 5)))))).
Definition outbus := (Cat (sub 52781 651 526 257 58 199) (Cat (pin 52782 743 660 32) (sub 52781 651 526 257 0 26))).

Definition load st := flag st 52777.
Definition packet st := if load st then val st fresh else val st prior.
Lemma valid_fresh : valid fresh.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma valid_prior : valid prior.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma valid_out : valid outbus.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma chosen : word st 52781 = packet st.
Proof.
  destruct (mux d st H 52781 651 526 257 52777 (expr fresh) (expr prior) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 52777 509 441 ltac:(vm_compute;auto))
    (evaluate d st _ H valid_fresh) (evaluate d st _ H valid_prior)) as [_ Y].
  change (rd d st 52781 = value 257 (packet st)) in Y.
  rewrite (proj1 (typed _ _ H 651 526 52781 257 ltac:(vm_compute;auto))) in Y.
  unfold word at 1. now rewrite Y.
Qed.
Lemma shifted : PhysicalGuard.read d st 2 true ->
  word st 329598 = val st outbus.
Proof.
  intro R. exact (driven d st outbus 329598 744 740 true H R valid_out ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity)).
Qed.
End Circuit.
End CsrNormalSlotMux.
