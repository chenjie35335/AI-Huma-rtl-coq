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
From Huma Require Import HumaDutCauseRef.
From Huma Require Import HumaDutCauseStep HumaDutIrqTval.
Module TvalStep.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma reference : flag st 208728 = true ->
  DutTrace.signal st 100551 32 (if ModeRef.delegate st then word st 232779 else 0) /\
  DutTrace.signal st 100661 32 (if ModeRef.delegate st then 0 else word st 232804).
Proof.
  intro A. pose proof (tap_bit d st H 208728 160 14 ltac:(vm_compute;auto)) as I. rewrite A in I.
  assert (code : good d st 32 (RV.lit 32 0) 0) by (split;[lia|reflexivity]).
  pose proof (CauseRef.choose d st H 224468 28 (node 232779) (RV.lit 32 0) _ _ ltac:(vm_compute;reflexivity)
    (PhysicalPc.get _ _ H 232779 32 846 813 ltac:(vm_compute;auto)) code) as M.
  pose proof (CauseRef.choose d st H 224453 22 (RV.lit 32 0) (node 232804) _ _ ltac:(vm_compute;reflexivity)
    code (PhysicalPc.get _ _ H 232804 32 846 838 ltac:(vm_compute;auto))) as S.
  split.
  - destruct (LoadLogic.mux d st H 100551 840 203 32 208728 (node 224468) (node 83947)
      _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) I M
      (PhysicalPc.get _ _ H 83947 32 840 36 ltac:(vm_compute;auto))) as [P V].
    split;[exact P|]. rewrite <- (proj1 (typed _ _ H 840 203 100551 32 ltac:(vm_compute;auto))). exact V.
  - destruct (LoadLogic.mux d st H 100661 840 204 32 208728 (node 224453) (node 89898)
      _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) I S
      (PhysicalPc.get _ _ H 89898 32 840 37 ltac:(vm_compute;auto))) as [P V].
    split;[exact P|]. rewrite <- (proj1 (typed _ _ H 840 204 100661 32 ltac:(vm_compute;auto))). exact V.
Qed.
End Circuit.
Theorem transitions start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> CsrIrq.taken old = true -> IrqExact.aligned old ->
  transition st i bank41 /\ transition st i bank48.
Proof.
  intros L old st i A T D.
  destruct (DutEdge.at_edge _ _ _ _ L) as [p [P U]].
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (proj1 (EdgeRetire.active_iff _ _ _ _ L) A) as E.
  pose proof (proj2 (IrqExact.route _ _ _ _ i L E T) D) as R.
  pose proof (IrqExact.accepted _ _ _ _ i L E T) as B.
  assert (F : flag st 208728 = true) by (rewrite (Interrupt.selected d st H A);exact (proj2 B)).
  destruct (reference d st H F) as [M S].
  assert (K : LdEnable.trap old = true) by (unfold LdEnable.trap;rewrite T;reflexivity).
  pose proof (ModeEvent.last _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L))
    (ModeEvent.flush p old P K)) as Y.
  pose proof (IrqTval.dut41 p old P st U T) as X.
  pose proof (IrqTval.dut48 p old P st U T) as Z0.
  fold old st in R. rewrite (IrqTarget.machine p old P T),R in X,Z0.
  split.
  - refine (CauseStep.commit st i bank41 _ Y (proj1 (proj1 (PhysicalPc.get _ _ H 232779 32 846 813 ltac:(vm_compute;auto)))) _ M).
    destruct (ModeRef.delegate st);exact X.
  - refine (CauseStep.commit st i bank48 _ Y (proj1 (proj1 (PhysicalPc.get _ _ H 232804 32 846 838 ltac:(vm_compute;auto)))) _ S).
    destruct (ModeRef.delegate st);exact Z0.
Qed.
Theorem ports start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  CsrIrq.taken old = true -> IrqExact.aligned old ->
  passes st 41 /\ passes st 48.
Proof.
  intros L old st T D. split.
  - apply (when_active _ _ _ _ 41 L ltac:(lia)). intro A.
    apply (CsrRoute.on_trace _ _ _ _ _ _ L pin41 ltac:(lia)).
    apply PhysicalCsr.transfer. exact (proj1 (transitions _ _ _ _ L A T D)).
  - apply (when_active _ _ _ _ 48 L ltac:(lia)). intro A.
    apply (CsrRoute.on_trace _ _ _ _ _ _ L pin48 ltac:(lia)).
    apply PhysicalCsr.transfer. exact (proj2 (transitions _ _ _ _ L A T D)).
Qed.
End TvalStep.
