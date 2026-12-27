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
From Huma Require Import HumaDutIrqAllow HumaDutModeTrace HumaDutIrqWinner HumaDutIrqWindow HumaDutReclaim.
From Huma Require Import HumaDutStatusBits HumaCsrChecker.
Import StatusBits.
Local Open Scope Z_scope.
From Huma Require Import HumaDutStatusDut HumaDutStatusRef.
Module StatusStep.
Lemma permitted old : any (IrqSources.sg old) = true ->
  word old 235493 = 0 \/ word old 235493 = 1.
Proof.
  unfold IrqSources.sg,IrqAllow.gs,global_s.
  destruct (word old 235493 =? 0) eqn:U;[left;apply Z.eqb_eq;exact U|].
  destruct (word old 235493 =? 1) eqn:S;[right;apply Z.eqb_eq;exact S|discriminate].
Qed.
Theorem transition33 start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> CsrIrq.taken old = true -> IrqExact.aligned old ->
  transition st i bank33.
Proof.
  intros L old st i A T D.
  destruct (DutEdge.at_edge _ _ _ _ L) as [p [P U]].
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (proj1 (EdgeRetire.active_iff _ _ _ _ L) A) as E.
  pose proof (proj2 (IrqExact.route _ _ _ _ i L E T) D) as R.
  pose proof (IrqExact.accepted _ _ _ _ i L E T) as B.
  assert (F : flag st 208728 = true) by (rewrite (Interrupt.selected d st H A);exact (proj2 B)).
  pose proof (StatusRef.result d st H F) as M.
  assert (K : LdEnable.trap old = true) by (unfold LdEnable.trap;rewrite T;reflexivity).
  pose proof (ModeEvent.last _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L))
    (ModeEvent.flush p old P K)) as Y.
  pose proof (StatusDut.captured p old P st U T) as X.
  destruct (ModeTrace.captured _ _ _ _ L) as [Q [_ Z0]].
  fold old st in Q,Z0,R. rewrite Q,Z0 in M. unfold TrapLogic.mode in M.
  unfold StatusDut.saved in X. rewrite (IrqTarget.machine p old P T),R,negb_involutive in X.
  refine (CauseStep.commit st i bank33 _ Y (proj1 (proj1 (PhysicalPc.get _ _ H 232778 32 846 812 ltac:(vm_compute;auto)))) _ M).
  change (word st 232791 = StatusBits.reference (ModeRef.delegate st) (word old 235490) (word old 235493)).
  rewrite X. destruct (ModeRef.delegate st).
  - apply supervisor_match. apply permitted.
    pose proof (proj1 (IrqExact.samples _ _ _ _ i L E)) as I.
    pose proof (proj1 (IrqSources.pending p old P (proj1 (IrqWindow.event _ _ _ _ i L E)))) as G.
    fold old in I. unfold IrqWinner.incoming in I. rewrite <- G,R in I. exact (eq_trans (eq_sym I) T).
  - apply machine_match.
Qed.
Theorem ports start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  CsrIrq.taken old = true -> IrqExact.aligned old -> passes st 33 /\ passes st 49.
Proof.
  intros L old st T D.
  assert (X : passes st 33).
  { apply (when_active _ _ _ _ 33 L ltac:(lia)). intro A.
    apply (CsrRoute.on_trace _ _ _ _ _ _ L pin33 ltac:(lia)).
    apply PhysicalCsr.transfer. exact (transition33 _ _ _ _ L A T D). }
  exact (conj X (proj1 (CsrAlias.aliases _ _ _ _ 33 49 L ltac:(left;reflexivity)) X)).
Qed.
End StatusStep.
