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
From Huma Require Import HumaDutIrqHold HumaDutIrqBits HumaDutIrqPack HumaDutIrqCapture HumaDutInput.
From Huma Require Import HumaDutSeip.
Module IrqMasks.
Theorem transitions start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> CsrIrq.taken old = true ->
  transition st i bank38 /\ (Seip.stable (env j) old -> transition st i bank37).
Proof.
  intros L old st i A T.
  destruct (DutEdge.at_edge _ _ _ _ L) as [p [P U]].
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (proj1 (EdgeRetire.active_iff _ _ _ _ L) A) as E.
  pose proof (IrqExact.accepted _ _ _ _ i L E T) as B.
  pose proof (tap_bit d st H 208728 160 14 ltac:(vm_compute;auto)) as I.
  fold old st in B,H.
  rewrite (Interrupt.selected d st H A),(proj2 B) in I.
  pose proof (proj1 (CsrCause.controls p old P T)) as W.
  assert (K : LdEnable.trap old = true) by (unfold LdEnable.trap;rewrite T;reflexivity).
  pose proof (ModeEvent.last _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L))
    (ModeEvent.flush p old P K)) as Y.
  split.
  - pose proof (PhysicalPc.get _ _ H 232773 32 846 807 ltac:(vm_compute;auto)) as Q.
    destruct (LoadLogic.mux d st H 100508 834 503 32 208728 (node 232773) (node 80757)
      _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) I Q
      (PhysicalPc.get _ _ H 80757 32 834 142 ltac:(vm_compute;auto))) as [N V].
    refine (CauseStep.commit st i bank38 (word st 232773) Y (proj1 (proj1 Q))
      (IrqHold.captured p old P st U W) _).
    change (DutTrace.signal st 100508 32 (word st 232773)).
    split;[exact N|]. rewrite <- (proj1 (typed _ _ H 834 503 100508 32 ltac:(vm_compute;auto))). exact V.
  - intro S. pose proof (PhysicalPc.get _ _ H 232774 32 846 808 ltac:(vm_compute;auto)) as Q.
    destruct (LoadLogic.mux d st H 100545 834 504 32 208728 (node 232774) (node 83010)
      _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) I Q
      (PhysicalPc.get _ _ H 83010 32 834 143 ltac:(vm_compute;auto))) as [N V].
    refine (CauseStep.commit st i bank37 (word st 232774) Y (proj1 (proj1 Q))
      (Seip.captured _ _ _ _ L W S) _).
    change (DutTrace.signal st 100545 32 (word st 232774)).
    split;[exact N|]. rewrite <- (proj1 (typed _ _ H 834 504 100545 32 ltac:(vm_compute;auto))). exact V.
Qed.
Theorem ports start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  CsrIrq.taken old = true ->
  (passes st 38 /\ passes st 50) /\ (Seip.stable (env j) old -> passes st 37 /\ passes st 51).
Proof.
  intros L old st T. split.
  - assert (X : passes st 38).
    { apply (when_active _ _ _ _ 38 L ltac:(lia)). intro A.
      apply (CsrRoute.on_trace _ _ _ _ _ _ L pin38 ltac:(lia)).
      apply PhysicalCsr.transfer. exact (proj1 (transitions _ _ _ _ L A T)). }
    exact (conj X (proj1 (CsrAlias.aliases _ _ _ _ 38 50 L ltac:(right;left;reflexivity)) X)).
  - intro S. assert (X : passes st 37).
    { apply (when_active _ _ _ _ 37 L ltac:(lia)). intro A.
      apply (CsrRoute.on_trace _ _ _ _ _ _ L pin37 ltac:(lia)).
      apply PhysicalCsr.transfer. exact (proj2 (transitions _ _ _ _ L A T) S). }
    exact (conj X (proj1 (CsrAlias.aliases _ _ _ _ 37 51 L ltac:(right;right;left;reflexivity)) X)).
Qed.
End IrqMasks.
