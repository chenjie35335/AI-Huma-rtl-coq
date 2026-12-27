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
From Huma Require Import HumaDutCsrNormalReadDut HumaDutCsrNormalPort
  HumaDutCsrNormalBank HumaDutCsrNormalPins.
Module CsrNormalRead.
Definition shared c :=
  c = BankPins.csr34 \/ c = BankPins.csr46 \/ c = BankPins.csr52 \/ c = BankPins.csr53 \/
  c = CsrNormalPins.csr39 \/ c = CsrNormalPins.csr40 \/ c = CsrNormalPins.csr41 \/
  c = CsrNormalPins.csr45 \/ c = CsrNormalPins.csr47 \/ c = CsrNormalPins.csr48.
Lemma normal n c : CsrNormalPins.lookup n = Some c -> shared c.
Proof.
  repeat first [discriminate|destruct n].
  all: intro E;inversion E;subst c;unfold shared;tauto.
Qed.
Lemma bank n c : CsrNormalBank.shared n = true -> BankPins.lookup n = Some c -> shared c.
Proof.
  unfold CsrNormalBank.shared. rewrite !orb_true_iff,!Nat.eqb_eq.
  intros [[[->| ->]| ->]| ->] E;inversion E;subst c;unfold shared;tauto.
Qed.
Section Circuit.
Variables d old st:State.
Hypothesis H:observed d old.
Hypothesis U:DutEdge.updates d old st.
Lemma capture x p n q :
  row_at cells 846 p = Some (EdgeRetire.register x 32 q) ->
  located 848 n q 32 ->
  CsrNormalPort.read_csr old = word old q ->
  word st x = CsrNormalPort.read_csr old.
Proof.
  intros X Q ->. exact (CsrReadonly.sample d old H st x 32 q 846 p 848 n _ U X Q ltac:(lia)
    (PhysicalPc.get _ _ H _ _ _ _ Q)).
Qed.
Lemma dut c : shared c -> CsrReadonly.write old (addr c) = true ->
  word st (pre (cs c)) = CsrNormalPort.read_csr old.
Proof.
  intros V E. apply andb_true_iff in E as [_ E]. apply Z.eqb_eq in E.
  pose proof (CsrNormalReadDut.bus _ _ H) as X. rewrite E in X.
  destruct V as [->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]].
  - apply (capture 232777 811 848 235489 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)).
    cbn [addr BankPins.csr34 BankPins.csr46 BankPins.csr52 BankPins.csr53
      CsrNormalPins.csr39 CsrNormalPins.csr40 CsrNormalPins.csr41 CsrNormalPins.csr45
      CsrNormalPins.csr47 CsrNormalPins.csr48 Z.eqb Pos.eqb] in X.
    rewrite ?Z.lor_0_l,?Z.lor_0_r in X. exact X.
  - apply (capture 232805 839 836 235477 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)).
    cbn [addr BankPins.csr34 BankPins.csr46 BankPins.csr52 BankPins.csr53
      CsrNormalPins.csr39 CsrNormalPins.csr40 CsrNormalPins.csr41 CsrNormalPins.csr45
      CsrNormalPins.csr47 CsrNormalPins.csr48 Z.eqb Pos.eqb] in X.
    rewrite ?Z.lor_0_l,?Z.lor_0_r in X. exact X.
  - apply (capture 232803 837 838 235479 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)).
    cbn [addr BankPins.csr34 BankPins.csr46 BankPins.csr52 BankPins.csr53
      CsrNormalPins.csr39 CsrNormalPins.csr40 CsrNormalPins.csr41 CsrNormalPins.csr45
      CsrNormalPins.csr47 CsrNormalPins.csr48 Z.eqb Pos.eqb] in X.
    rewrite ?Z.lor_0_l,?Z.lor_0_r in X. exact X.
  - apply (capture 232800 834 840 235481 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)).
    cbn [addr BankPins.csr34 BankPins.csr46 BankPins.csr52 BankPins.csr53
      CsrNormalPins.csr39 CsrNormalPins.csr40 CsrNormalPins.csr41 CsrNormalPins.csr45
      CsrNormalPins.csr47 CsrNormalPins.csr48 Z.eqb Pos.eqb] in X.
    rewrite ?Z.lor_0_l,?Z.lor_0_r in X. exact X.
  - apply (capture 232770 804 843 235484 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)).
    cbn [addr BankPins.csr34 BankPins.csr46 BankPins.csr52 BankPins.csr53
      CsrNormalPins.csr39 CsrNormalPins.csr40 CsrNormalPins.csr41 CsrNormalPins.csr45
      CsrNormalPins.csr47 CsrNormalPins.csr48 Z.eqb Pos.eqb] in X.
    rewrite ?Z.lor_0_l,?Z.lor_0_r in X. exact X.
  - apply (capture 232768 802 844 235485 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)).
    cbn [addr BankPins.csr34 BankPins.csr46 BankPins.csr52 BankPins.csr53
      CsrNormalPins.csr39 CsrNormalPins.csr40 CsrNormalPins.csr41 CsrNormalPins.csr45
      CsrNormalPins.csr47 CsrNormalPins.csr48 Z.eqb Pos.eqb] in X.
    rewrite ?Z.lor_0_l,?Z.lor_0_r in X. exact X.
  - apply (capture 232779 813 847 235488 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)).
    cbn [addr BankPins.csr34 BankPins.csr46 BankPins.csr52 BankPins.csr53
      CsrNormalPins.csr39 CsrNormalPins.csr40 CsrNormalPins.csr41 CsrNormalPins.csr45
      CsrNormalPins.csr47 CsrNormalPins.csr48 Z.eqb Pos.eqb] in X.
    rewrite ?Z.lor_0_l,?Z.lor_0_r in X. exact X.
  - apply (capture 232801 835 837 235478 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)).
    cbn [addr BankPins.csr34 BankPins.csr46 BankPins.csr52 BankPins.csr53
      CsrNormalPins.csr39 CsrNormalPins.csr40 CsrNormalPins.csr41 CsrNormalPins.csr45
      CsrNormalPins.csr47 CsrNormalPins.csr48 Z.eqb Pos.eqb] in X.
    rewrite ?Z.lor_0_l,?Z.lor_0_r in X. exact X.
  - apply (capture 232802 836 835 235476 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)).
    cbn [addr BankPins.csr34 BankPins.csr46 BankPins.csr52 BankPins.csr53
      CsrNormalPins.csr39 CsrNormalPins.csr40 CsrNormalPins.csr41 CsrNormalPins.csr45
      CsrNormalPins.csr47 CsrNormalPins.csr48 Z.eqb Pos.eqb] in X.
    rewrite ?Z.lor_0_l,?Z.lor_0_r in X. exact X.
  - apply (capture 232804 838 839 235480 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)).
    cbn [addr BankPins.csr34 BankPins.csr46 BankPins.csr52 BankPins.csr53
      CsrNormalPins.csr39 CsrNormalPins.csr40 CsrNormalPins.csr41 CsrNormalPins.csr45
      CsrNormalPins.csr47 CsrNormalPins.csr48 Z.eqb Pos.eqb] in X.
    rewrite ?Z.lor_0_l,?Z.lor_0_r in X. exact X.
Qed.
End Circuit.
End CsrNormalRead.
