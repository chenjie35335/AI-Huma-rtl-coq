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
From Huma Require Import HumaDutFtqPcRead HumaDutNpcRob HumaDutCapture HumaDutCapture0 HumaDutSlotsBank0 HumaDutInput.
From Huma Require Import HumaDutEpcTrace HumaDutIrqEpc HumaDutEpcRef.
Module EpcStep.
Definition even old := FtqPcRead.pc old mod 2 = 0.
Definition covered old machine := flag old 57020 <> machine \/ even old.
Theorem transitions start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> CsrIrq.taken old = true -> IrqExact.aligned old ->
  (covered old true -> transition st i bank39) /\ (covered old false -> transition st i bank47).
Proof.
  intros L old st i A T D.
  destruct (DutEdge.at_edge _ _ _ _ L) as [p [P U]].
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (proj1 (EdgeRetire.active_iff _ _ _ _ L) A) as E.
  pose proof (proj2 (IrqExact.route _ _ _ _ i L E T) D) as R.
  pose proof (IrqExact.accepted _ _ _ _ i L E T) as B.
  assert (F : flag st 208728 = true) by (rewrite (Interrupt.selected d st H A);exact (proj2 B)).
  destruct (EpcRef.reference d st H F) as [M S].
  assert (K : LdEnable.trap old = true) by (unfold LdEnable.trap;rewrite T;reflexivity).
  pose proof (ModeEvent.last _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L))
    (ModeEvent.flush p old P K)) as Y.
  pose proof (IrqEpc.dut39 p old P st U T) as X.
  pose proof (IrqEpc.dut47 p old P st U T) as Z0.
  fold old st in R. rewrite (IrqTarget.machine p old P T),R in X,Z0.
  pose proof (proj2 (EpcTrace.report _ _ _ _ L A K)) as PC.
  pose proof (proj1 (EpcTrace.paired _ _ _ _ (DutEdge.previous _ _ _ _ L))) as V.
  fold old st in PC,V. rewrite PC in M,S.
  assert (G : even old -> EpcRef.base (word old 130106) = word old 130106).
  { intro W. apply EpcRef.exact. rewrite V. exact W. }
  split.
  - intro W. refine (CauseStep.commit st i bank39 _ Y (proj1 (proj1 (PhysicalPc.get _ _ H 232770 32 846 804 ltac:(vm_compute;auto)))) _ M).
    unfold covered in W. rewrite (IrqTarget.machine p old P T),R in W.
    destruct (ModeRef.delegate st);[exact X|].
    destruct W as [W|W];[contradiction W;reflexivity|rewrite (G W);exact X].
  - intro W. refine (CauseStep.commit st i bank47 _ Y (proj1 (proj1 (PhysicalPc.get _ _ H 232802 32 846 836 ltac:(vm_compute;auto)))) _ S).
    unfold covered in W. rewrite (IrqTarget.machine p old P T),R in W.
    destruct (ModeRef.delegate st);[|exact Z0].
    destruct W as [W|W];[contradiction W;reflexivity|rewrite (G W);exact Z0].
Qed.
Theorem ports start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  CsrIrq.taken old = true -> IrqExact.aligned old ->
  (covered old true -> passes st 39) /\ (covered old false -> passes st 47).
Proof.
  intros L old st T D. split.
  - intro W. apply (when_active _ _ _ _ 39 L ltac:(lia)). intro A.
    apply (CsrRoute.on_trace _ _ _ _ _ _ L pin39 ltac:(lia)).
    apply PhysicalCsr.transfer. exact (proj1 (transitions _ _ _ _ L A T D) W).
  - intro W. apply (when_active _ _ _ _ 47 L ltac:(lia)). intro A.
    apply (CsrRoute.on_trace _ _ _ _ _ _ L pin47 ltac:(lia)).
    apply PhysicalCsr.transfer. exact (proj2 (transitions _ _ _ _ L A T D) W).
Qed.
End EpcStep.

