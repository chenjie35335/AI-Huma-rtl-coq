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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutPriority HumaDutEdge
 HumaDutCsrIrq HumaDutIrqPolicy HumaDutRedirect HumaDutNpcNextControl
 HumaDutSeqTotal HumaDutNpc HumaDutNpcNextOrigin HumaDutPclenHold HumaDutPclenNext HumaDutPclenFifoOrigin.
Import Bus.
From Huma Require Import HumaDutNpcNextProducer HumaDutPclenFifoNext.
From Huma Require Import HumaDutPclenShared HumaDutNpcNextFifo HumaDutMatchFront HumaDutMatchSource.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutLoadCore HumaDutLoadHistory
 HumaDutNpcNextChain HumaDutNpcNextImm HumaDutNpcNextField HumaDutNpcNextCond
 HumaDutNpcNextHistory HumaDutSeqCompare HumaDutSeqFetch HumaDutNoWrite
 HumaDutModeNextPolicy HumaDutModeNextFlush HumaDutEdgeRetire HumaDutChecker
 HumaDutFetchLine HumaDutRdStep HumaDutIrqExact HumaDutPclenSharedNext.
From Huma Require Import HumaDutPclenDecode.
Import PclenDecode.
From Huma Require Import HumaDutPclenDecodeNext HumaDutStqProtocol HumaDutLdEnable
 HumaDutMemStep HumaDutSqNextReplay HumaDutMatchReplay HumaDutRetire.
From Huma Require Import HumaDutPclenIdu HumaDutPclenDispatch HumaDutMatchRobPath.
Module PclenQueue.
(* Follow the issuing instruction through the decode and rename holding
   stages and the banked ROB. A non-branch decode discharges the sequential
   case outright. If IDU and the ROB disagree, only then inspect the
   function code and comparator, preserving untaken and reserved cases. *)
Definition consistent env snapshots j st i :=
  match MatchRobPath.retired env snapshots j i with
  | None => True
  | Some (t,l) =>
    let issue := fst (snapshots t) in
    PclenIdu.control issue l = true -> sequential st (PclenIdu.insn issue l)
  end.
Definition regular env snapshots j st i :=
  if PclenDispatch.memory (fst (SqNextReplay.selected snapshots j i))
  then True else consistent env snapshots j st i.
Definition paths env snapshots j old st i :=
  if CsrIrq.taken old || CsrIrq.synchronous old then IrqPolicy.paths old st i
  else if negb (word old 89879 =? 0) then Redirect.chosen old = NpcNextControl.successor old st i
  else if Npc.ctl old i then NpcNextProducer.aligned snapshots j old st i
  else regular env snapshots j st i /\ PclenSharedNext.fallback env snapshots j i.
Theorem check seed env snapshots j st i :
  DutTrace.legal seed env snapshots (S j) ->
  (consistent env snapshots j st i <-> sequential st (MatchReplay.dispatched snapshots j i)).
Proof.
  intro L. unfold consistent.
  rewrite (MatchRobPath.exact_word _ _ _ _ i (DutEdge.previous _ _ _ _ L)).
  destruct (MatchRobPath.retired env snapshots j i) as [[t l]|] eqn:E.
  - destruct (MatchRobPath.bounds _ _ _ _ _ _ E) as [B T].
    pose proof (NpcNextHistory.earlier _ _ _ _ t L ltac:(lia)) as P.
    destruct (Frame.at_edge _ _ _ _ P) as [d H].
    set (issue := fst (snapshots t)).
    change ((PclenIdu.control issue l = true -> sequential st (PclenIdu.insn issue l)) <->
      sequential st (PclenIdu.insn issue l)).
    split;[|auto]. intro K. destruct (PclenIdu.control issue l) eqn:Q;[auto|].
    apply ordinary. intro C. pose proof (proj2 (PclenIdu.decode d issue l H B) C) as X. congruence.
  - change (True <-> sequential st 0). split;[intro;left;reflexivity|auto].
Qed.
Theorem equivalent seed env snapshots j old st i :
  DutTrace.legal seed env snapshots (S j) ->
  (paths env snapshots j old st i <-> PclenDispatch.paths env snapshots j old st i).
Proof.
  intro L. unfold paths,PclenDispatch.paths.
  destruct (CsrIrq.taken old || CsrIrq.synchronous old);[reflexivity|].
  destruct (negb (word old 89879 =? 0));[reflexivity|].
  destruct (Npc.ctl old i);[reflexivity|].
  unfold regular,PclenDispatch.regular.
  destruct (PclenDispatch.memory _);[reflexivity|].
  rewrite (check _ _ _ _ _ _ L). reflexivity.
Qed.
Theorem reduce seed env snapshots j :
  DutTrace.legal seed env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let old := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) old i ->
  IrqPolicy.arbitration old st -> ModeNextPolicy.route old st i ->
  (CsrIrq.taken old = false -> PhysicalChecker.matching old st i) ->
  (LdEnable.trap old = false -> MemStep.contract snapshots j i) ->
  paths env snapshots j old st i -> IrqPolicy.paths old st i.
Proof.
  intros L st old i E A R I M N.
  exact (PclenDispatch.reduce _ _ _ _ L E A R I M (proj1 (equivalent _ _ _ _ _ _ _ L) N)).
Qed.
End PclenQueue.
