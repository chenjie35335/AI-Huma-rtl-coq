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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutLdEnable HumaDutPriority.
Import LdEnable.
From Huma Require Import HumaDutLdTrace HumaDutCommit HumaDutCsrEvent HumaDutLoadHistory
  HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadAddress HumaDutNpcFetch.
Import LoadLogic.
From Huma Require Import HumaDutReadTree HumaDutReadRoute HumaDutReadZero.
From Huma Require Import HumaDutPc. Import PhysicalPc.
From Huma Require Import HumaDutLdClass HumaDutResultRd.
From Huma Require Import HumaDutRobWrite HumaDutRobMask HumaDutWritePath HumaDutChecker
 HumaDutFetchLine HumaDutRobFlags HumaDutResultPath.
From Huma Require Import HumaDutSlotsBank0 HumaDutCapture0.
From Huma Require Import HumaDutNoWrite HumaDutResult HumaDutResultCommon HumaDutResultGraph
  HumaDutLdStep HumaDutWbBase HumaDutPrf.
Import NoWrite.
From Huma Require Import HumaDutRdDecode HumaDutRdPlan HumaDutRdLookup HumaDutRdStep.
From Huma Require Import HumaDutUValue.
Module UStep.
Definition normal prev st i :=
  match UValue.write st (insn prev i) (prior prev i pc pc_in) with
  | None => RobMask.writes prev i = false
  | Some y => RobFlags.on prev i 85 = true /\ RobFlags.exceptions prev i = false /\
    RobFlags.on prev i 86 = false /\ Dest.dest prev i = WritePath.field prev i /\
    Prf.result prev st i = y
  end.
Definition contract prev st i :=
  if CsrIrq.taken prev then True else
  if CsrIrq.synchronous prev then RobWrite.breakpoint prev i else
  if skip (insn prev i) then RobMask.writes prev i = false else normal prev st i.
Local Opaque RdLookup.source UValue.write.
Theorem equivalent start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> CsrIrq.arbitration prev st ->
  (CsrIrq.taken prev = false -> PhysicalChecker.matching prev st i) ->
  (contract prev st i <-> RdStep.contract prev st i).
Proof.
  intros L st prev i A C M. unfold contract,RdStep.contract.
  destruct (CsrIrq.taken prev) eqn:T;[reflexivity|].
  destruct (CsrIrq.synchronous prev) eqn:S;[reflexivity|].
  destruct (skip (insn prev i));[reflexivity|].
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (RdStep.accepted d st prev H A C T S) as E.
  pose proof (LoadFetch.fetch _ _ _ _ L A) as Y. fold st i in Y. rewrite E in Y.
  destruct (Slots.on_trace _ _ _ _ L) as [B G].
  pose proof (FetchLine.previous _ _ _ _ i L B) as X.
  fold st prev in X. rewrite X,<- (M eq_refl (or_intror E)) in Y. fold (insn prev i) in Y.
  pose proof (G _ pc_checked) as P. unfold Bus.selected in P.
  rewrite (Capture.previous _ _ _ _ _ _ _ L pc_ff) in P.
  change (DutTrace.signal st 104617 32 (prior prev i pc pc_in)) in P.
  assert (Q : holds d st 104617 32 (prior prev i pc pc_in)).
  { exact (conj (proj1 P) (read_at _ _ H 104617 32 105 115 _ ltac:(vm_compute;auto) P)). }
  pose proof (LdStep.irq d st H A) as I. rewrite <- (proj1 C),T in I.
  rewrite (proj2 C T) in S.
  pose proof (UValue.value_on_bus d st H _ Q A E
    (LdStep.zero d st H 208728 160 14 ltac:(vm_compute;auto) I)
    (LdStep.zero d st H 99521 831 429 ltac:(vm_compute;auto) S)) as F.
  cbv zeta in F. rewrite Y in F. unfold normal,RdStep.normal. rewrite <- F.
  destruct (RdLookup.source st (insn prev i));reflexivity.
Qed.
End UStep.
