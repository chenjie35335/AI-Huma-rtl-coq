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
From Huma Require Import HumaDutGrant HumaDutSqNormal HumaDutSeqTotal HumaDutUpstream
  HumaDutChecker HumaDutPriority HumaDutLdStep HumaDutRobWrite HumaDutWalkTrace
  HumaDutFence HumaDutSafety.
From Huma Require Import HumaDutIrqFront HumaDutFetchValid HumaDutTransactions
  HumaDutWalkBank0 HumaDutWalkBank1 HumaDutWalkBank2 HumaDutReadTrace HumaDutTrapEffects.
From Huma Require Import HumaDutRetirement HumaDutModeStep HumaDutModePolicy HumaDutNoWrite HumaDutRedirectStep HumaDutDirectTrap HumaDutIrqPolicy.
From Huma Require Import HumaDutPc HumaDutModeRef HumaDutModeEvent HumaDutModeDut
  HumaDutIrqTarget HumaDutIrqVector HumaDutIrqExact HumaDutIrqSources HumaDutWbBase.
From Huma Require Import HumaDutCsrCause.
Module CauseRef.
Import CsrCause.
Definition encoded := join 32 4 (RV.lit 28 134217728) (node 208710).
Definition delegated := tap_expr 1 (Tap 224307 12 (Some 0) 156 944).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma code : good d st 32 encoded (encode (CsrIrq.cause st)).
Proof.
  pose proof (CsrIrq.code d st H) as C.
  destruct (packed true _ (proj1 C)) as [R E]. rewrite E in R. split;[exact R|].
  exact (join_value d st 28 4 (RV.lit 28 134217728) (node 208710) 134217728 _
    ltac:(lia) ltac:(lia) eq_refl (read_at _ _ H 208710 4 134 46 _ ltac:(vm_compute;auto) C)).
Qed.
Lemma choose k n b c y z :
  row_at cells 160 n = Some (assignment k 32 (VExprCond delegated b c)) ->
  good d st 32 b y -> good d st 32 c z ->
  good d st 32 (node k) (if ModeRef.delegate st then y else z).
Proof.
  intros T [Y U] [Z0 V].
  assert (M : 0 <= (if ModeRef.delegate st then y else z) < 2^32) by (destruct (ModeRef.delegate st);assumption).
  split;[exact M|]. apply (compute _ _ H _ _ _ _ _ _ T).
  apply resize_same;[lia|exact M|].
  unfold ev. cbn [evalExpr]. fold (ev d st). rewrite U,V.
  pose proof (RobFlags.bit_at d st H (Tap 224307 12 (Some 0) 156 944)
    ltac:(vm_compute;repeat constructor;discriminate)) as J.
  unfold delegated. rewrite J. unfold ModeRef.delegate,TrapLogic.bit_set. destruct (_ =? _);reflexivity.
Qed.
Lemma reference : flag st 208728 = true ->
  DutTrace.signal st 100543 32 (if ModeRef.delegate st then word st 232768 else encode (CsrIrq.cause st)) /\
  DutTrace.signal st 100656 32 (if ModeRef.delegate st then encode (CsrIrq.cause st) else word st 232801).
Proof.
  intro A. pose proof (tap_bit d st H 208728 160 14 ltac:(vm_compute;auto)) as I. rewrite A in I.
  pose proof (choose 224458 26 (node 232768) encoded _ _ ltac:(vm_compute;reflexivity)
    (PhysicalPc.get _ _ H 232768 32 846 802 ltac:(vm_compute;auto)) code) as M.
  pose proof (choose 224451 20 encoded (node 232801) _ _ ltac:(vm_compute;reflexivity)
    code (PhysicalPc.get _ _ H 232801 32 846 835 ltac:(vm_compute;auto))) as S.
  split.
  - destruct (LoadLogic.mux d st H 100543 837 284 32 208728 (node 224458) (node 82215)
      _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) I M
      (PhysicalPc.get _ _ H 82215 32 836 695 ltac:(vm_compute;auto))) as [P V].
    split;[exact P|]. rewrite <- (proj1 (typed _ _ H 837 284 100543 32 ltac:(vm_compute;auto))). exact V.
  - destruct (LoadLogic.mux d st H 100656 837 285 32 208728 (node 224451) (node 89436)
      _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) I S
      (PhysicalPc.get _ _ H 89436 32 836 696 ltac:(vm_compute;auto))) as [P V].
    split;[exact P|]. rewrite <- (proj1 (typed _ _ H 837 285 100656 32 ltac:(vm_compute;auto))). exact V.
Qed.
End Circuit.
End CauseRef.
