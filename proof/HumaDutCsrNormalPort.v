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
From Huma Require Import HumaDutCsrNormalData HumaDutInput HumaCsrChecker.
Import Frame LoadLogic CsrNormalData Bus.
Local Open Scope Z_scope.
Module CsrNormalPort.
Definition ctrl old := word old 235495.
Definition operand old := word old 235496.
Definition read_csr old := word old 57253.
Definition result old :=
  if ctrl old =? 2 then Z.lor (operand old) (read_csr old) else
  if ctrl old =? 3 then Z.land (inv32 (operand old)) (read_csr old) else operand old.
Definition choice := join 2 1 (node 323820) (node 323819).
Definition pick_bit n := VExprPriSelectConstRange choice (RV.num n) (RV.num n).
Definition tree :=
  VExprCond (VExprBinOp VBinBAnd choice (VExprBinOp VBinSub choice (RV.lit 2 1)))
    (node 379673) (VExprCond (pick_bit 1) (node 57261) (VExprCond (pick_bit 0) (node 57263) (node 235496))).
Section Circuit.
Variables d old : State.
Hypothesis H : observed d old.
Local Notation G := (good d old 32).
Lemma sel k n a :
  row_at cells 8 n = Some (eqn k (test (node 235495) (RV.lit 2 a))) ->
  0 <= a < 2^2 -> PhysicalGuard.read d old k (ctrl old =? a).
Proof.
  intros T A. apply (compute _ _ H _ _ _ _ _ _ T).
  destruct (typed _ _ H 848 854 235495 2 ltac:(vm_compute;auto)) as [R [x [W X]]].
  unfold ctrl,word. rewrite X. unfold ev,test,node,RV.resize,RV.cast.
  cbn [evalExpr sfbits]. unfold rd in R. rewrite R,X.
  change (ev d old (RV.resize 1 (RV.lit 1 (Z.b2z ((x mod 2^2) =? (a mod 2^2))))) =
    value 1 (Z.b2z (x =? a))).
  rewrite (Z.mod_small _ _ W),(Z.mod_small _ _ A). destruct (x =? a);reflexivity.
Qed.
Lemma written : routed d old -> word old 323818 = result old.
Proof.
  intro F. destruct (F 379673 7%nat 1327%nat ltac:(vm_compute;reflexivity)) as [u Y].
  assert (A : G (node 235496) (operand old)) by
    exact (PhysicalPc.get _ _ H 235496 32 848 855 ltac:(vm_compute;auto)).
  assert (B : G (node 57253) (read_csr old)) by
    exact (PhysicalPc.get _ _ H 57253 32 195 276 ltac:(vm_compute;auto)).
  pose proof (wiring32 d old H 57262 8 956 _ _ (invert _ _ _ _ A) ltac:(vm_compute;reflexivity)) as N.
  pose proof (wiring32 d old H 57261 196 767 _ _ (set_bits _ _ _ _ _ _ A B) ltac:(vm_compute;reflexivity)) as M.
  pose proof (wiring32 d old H 57263 196 768 _ _ (clear_bits _ _ _ _ _ _ N B) ltac:(vm_compute;reflexivity)) as P.
  pose proof (sel 323819 957 3 ltac:(vm_compute;reflexivity) ltac:(lia)) as X.
  pose proof (sel 323820 958 2 ltac:(vm_compute;reflexivity) ltac:(lia)) as Z0.
  apply (CsrWrite.same d old). apply (CsrWrite.drive _ _ H 323818 198 9 tree _
    ltac:(vm_compute;reflexivity)).
  - unfold result. destruct (ctrl old =? 2);[exact (proj1 M)|].
    destruct (ctrl old =? 3);[exact (proj1 P)|exact (proj1 A)].
  - destruct M as [_ M], P as [_ P], A as [_ A].
    unfold ev,tree,pick_bit,choice,join,node,RV.cast in *. cbn [evalExpr] in *.
    unfold PhysicalGuard.read in X,Z0. unfold rd in Y. rewrite M,P,A,X,Z0,Y.
    unfold result. destruct (ctrl old =? 2) eqn:E,(ctrl old =? 3) eqn:D;try reflexivity.
    apply Z.eqb_eq in E. apply Z.eqb_eq in D. lia.
Qed.
End Circuit.
Theorem edge start env snapshots j :
  DutTrace.legal start env snapshots j ->
  let old := fst (snapshots j) in word old 323818 = result old.
Proof.
  intros L old. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A B]]].
  apply (written _ _ H).
  intros k p n T. unfold input_at in T.
  destruct (row_at inputs p n) as [[h w b a e]|] eqn:E;[|contradiction].
  destruct a;[contradiction|]. change (h=k) in T. subst k.
  destruct (B _ _ _ E) as [v [_ X]]. eexists. exact (eq_trans (A _ _ _ E) X).
Qed.
End CsrNormalPort.
