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
Module CauseStep.
(* The abstract Modify witness includes every bit set in either value.
   It represents a full replacement after computing the actual trap data. *)
Definition replace q x := Modify Write (N.lor q x) (N.lor q x) x.
Lemma replaced q x : spec_post q (replace q x) = x.
Proof.
  cbn [spec_post replace masked_effect]. unfold merge. apply N.bits_inj. intro i.
  repeat rewrite N.lor_spec || rewrite N.ldiff_spec || rewrite N.land_spec.
  destruct (N.testbit q i),(N.testbit x i);reflexivity.
Qed.
Lemma commit st i c x :
  terminal st i = true -> 0<=word st (pre c) ->
  word st (post c) = x -> DutTrace.signal st (spec c) (Bus.width (bus c)) x ->
  transition st i c.
Proof.
  intros T R P S. pose proof (proj1 S) as B.
  set (q := Z.to_N (word st (pre c))). exists q,(replace q (Z.to_N x)).
  split;[unfold q;rewrite Z2N.id by lia;reflexivity|].
  assert (A : admissible (replace q (Z.to_N x))) by (apply N.land_diag).
  split;[exact A|]. rewrite T,(field_step _ _ A),replaced,Z2N.id by lia. exact (conj P S).
Qed.
Theorem transitions start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> CsrIrq.taken old = true -> IrqSources.domain old = true ->
  transition st i bank40 /\ transition st i bank45.
Proof.
  intros L old st i A T D.
  destruct (DutEdge.at_edge _ _ _ _ L) as [p [P U]].
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (proj1 (EdgeRetire.active_iff _ _ _ _ L) A) as E.
  destruct (proj2 (IrqExact.exact_domain _ _ _ _ i L E T) D) as [R C].
  pose proof (IrqExact.accepted _ _ _ _ i L E T) as B.
  assert (F : flag st 208728 = true) by (rewrite (Interrupt.selected d st H A);exact (proj2 B)).
  destruct (CauseRef.reference d st H F) as [M S].
  assert (K : LdEnable.trap old = true) by (unfold LdEnable.trap;rewrite T;reflexivity).
  pose proof (ModeEvent.last _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L))
    (ModeEvent.flush p old P K)) as Y.
  pose proof (CsrCause.dut40 p old P st U T) as X.
  pose proof (CsrCause.dut45 p old P st U T) as Z0.
  fold old st in R,C. rewrite (IrqTarget.machine p old P T),R,C in X,Z0.
  split.
  - refine (commit st i bank40 _ Y (proj1 (proj1 (PhysicalPc.get _ _ H 232768 32 846 802 ltac:(vm_compute;auto)))) _ M).
    destruct (ModeRef.delegate st);exact X.
  - refine (commit st i bank45 _ Y (proj1 (proj1 (PhysicalPc.get _ _ H 232801 32 846 835 ltac:(vm_compute;auto)))) _ S).
    destruct (ModeRef.delegate st);exact Z0.
Qed.
Theorem ports start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  CsrIrq.taken old = true -> IrqSources.domain old = true ->
  passes st 40 /\ passes st 45.
Proof.
  intros L old st T D. split.
  - apply (when_active _ _ _ _ 40 L ltac:(lia)). intro A.
    apply (CsrRoute.on_trace _ _ _ _ _ _ L pin40 ltac:(lia)).
    apply PhysicalCsr.transfer. exact (proj1 (transitions _ _ _ _ L A T D)).
  - apply (when_active _ _ _ _ 45 L ltac:(lia)). intro A.
    apply (CsrRoute.on_trace _ _ _ _ _ _ L pin45 ltac:(lia)).
    apply PhysicalCsr.transfer. exact (proj2 (transitions _ _ _ _ L A T D)).
Qed.
End CauseStep.
