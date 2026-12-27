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
From Huma Require Import HumaDutRetirement HumaDutModeStep HumaDutModePolicy HumaDutNoWrite HumaDutRedirectStep.
From Huma Require Import HumaDutVector HumaDutModeRef HumaDutNpcFetch HumaDutPc
  HumaDutCapture HumaDutCapture0 HumaDutSlotsBank0 HumaDutTrapCases.
Import Capture.
From Huma Require Import HumaDutIrqVector HumaDutIrqTarget HumaDutTvec HumaDutRedirect.
Module DirectTrap.
Definition vectored old st := Vector.tv old mod 4 = 1 /\ IrqVector.code old = CsrIrq.cause st.
Definition paths old st i :=
  if CsrIrq.taken old then Vector.direct old \/ vectored old st \/
    Redirect.vector old = Tvec.address (Vector.tv old) (CsrIrq.cause st)
  else RedirectStep.paths old st i.
Lemma reduce start env snapshots j i :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  paths old st i -> RedirectStep.paths old st i.
Proof.
  intros L old st P. unfold paths in P.
  destruct (CsrIrq.taken old) eqn:T;[|exact P].
  unfold RedirectStep.paths. rewrite T. intro D.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [p Q].
  assert (C : word st 208710 = CsrIrq.cause st).
  { unfold word. now rewrite (proj2 (CsrIrq.code d st H)). }
  rewrite C. destruct P as [A|[[A B]|A]];[contradiction| |exact A].
  rewrite (IrqVector.target p old Q T A), B. reflexivity.
Qed.
Theorem ports start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  CsrIrq.arbitration old st -> LdEnable.trap old = true ->
  TrapAgreement.mismatch old = false -> ModePolicy.route old st i ->
  passes st 27 /\ (paths old st i -> passes st 24).
Proof.
  intros L old st i C T M R. split.
  - apply (when_active _ _ _ _ 27 L ltac:(lia)). intro A.
    apply (CsrRoute.on_trace _ _ _ _ _ _ L pin27 ltac:(lia)).
    apply PhysicalCsr.transfer.
    exact (ModeStep.transition27 _ _ _ _ L A C M (ModePolicy.reduce _ _ _ _ i L R)).
  - intro D. apply (PhysicalPc.on_trace _ _ _ _ L). intro A.
    pose proof (proj1 (EdgeRetire.active_iff _ _ _ _ L) A) as E.
    pose proof (reduce _ _ _ _ i L D) as P.
    pose proof (RedirectStep.refine _ _ _ _ i L A C R M P) as Q.
    unfold PhysicalPc.result.
    rewrite (previous _ _ _ _ _ _ _ L pc_ff),(previous _ _ _ _ _ _ _ L nextpc_ff).
    exact (NpcFetch.flow _ _ _ _ L E (CsrIrq.event _ _ _ _ L C) (SeqTotal.refine _ _ _ _ L A Q)).
Qed.
Theorem interrupt start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  Interrupt.both old st -> flag old 56995 = negb (ModeRef.delegate st) ->
  forall n, (Retirement.irq_port n \/ n=27%nat \/ (n=24%nat /\ (Vector.direct old \/ vectored old st))) -> passes st n.
Proof.
  intros L old st B R n N.
  assert (C : CsrIrq.arbitration old st).
  { unfold CsrIrq.arbitration. rewrite (proj1 B),(proj2 B). split;congruence. }
  assert (T : LdEnable.trap old = true) by (unfold LdEnable.trap;rewrite (proj1 B);reflexivity).
  assert (M : TrapAgreement.mismatch old = false).
  { unfold TrapAgreement.mismatch,TrapCases.conflict. rewrite (proj1 B). reflexivity. }
  assert (U : ModePolicy.route old st (Slots.slot (env (S j)))).
  { unfold ModePolicy.route. rewrite (proj1 B).
    destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
    rewrite (IrqTarget.machine d old H (proj1 B)). exact R. }
  destruct (ports _ _ _ _ L C T M U) as [P Q].
  destruct N as [N|[->|[-> D]]];[exact (Retirement.interrupt _ _ _ _ L B n N)|exact P|apply Q].
  fold old st. unfold paths. rewrite (proj1 B). tauto.
Qed.
End DirectTrap.
