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
Module PclenDispatch.
Definition memory k := (k =? 5) || (k =? 6).
Definition regular snapshots j st i :=
  if memory (fst (SqNextReplay.selected snapshots j i)) then True
  else sequential st (MatchReplay.dispatched snapshots j i).
Definition paths env snapshots j old st i :=
  if CsrIrq.taken old || CsrIrq.synchronous old then IrqPolicy.paths old st i
  else if negb (word old 89879 =? 0) then Redirect.chosen old = NpcNextControl.successor old st i
  else if Npc.ctl old i then NpcNextProducer.aligned snapshots j old st i
  else regular snapshots j st i /\ PclenSharedNext.fallback env snapshots j i.
Lemma disjoint x :
  LoadHistory.loads (LoadHistory.key x) || StqProtocol.stores (LoadHistory.key x) = true ->
  NpcNextImm.enabled x = false.
Proof.
  unfold LoadHistory.loads,StqProtocol.stores,NpcNextImm.enabled,NpcNextField.br,
    NpcNextField.jalr,NpcNextField.jal.
  rewrite <- SeqFetch.key_low. generalize (LoadHistory.key x). intro k.
  repeat rewrite orb_true_iff. intro Ack.
  repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] end;
    apply Z.eqb_eq in Ack;subst k;reflexivity.
Qed.
Lemma memory_ok snapshots j st i :
  MemStep.contract snapshots j i -> memory (Npc.ty (fst (snapshots j)) i) = true ->
  sequential st (NoWrite.insn (fst (snapshots j)) i).
Proof.
  intros [[L _] [[S _] _]] A. left. apply disjoint.
  unfold memory in A. now rewrite <- L, <- S.
Qed.
Theorem equivalent seed env snapshots j :
  DutTrace.legal seed env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let old := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) old i ->
  (LdEnable.trap old = false -> MemStep.contract snapshots j i) ->
  (paths env snapshots j old st i <-> PclenDecodeNext.paths env snapshots j old st i).
Proof.
  intros L st old i E M. unfold paths,PclenDecodeNext.paths,PclenDecodeNext.route.
  destruct (CsrIrq.taken old || CsrIrq.synchronous old) eqn:T;[reflexivity|].
  destruct (negb (word old 89879 =? 0));[reflexivity|].
  destruct (Npc.ctl old i);[reflexivity|].
  pose proof (proj1 (SqNextReplay.event _ _ _ _ i L E)) as K. fold old in K.
  unfold regular. rewrite <- K. destruct (memory (Npc.ty old i)) eqn:A.
  - pose proof (memory_ok _ _ st _ (M T) A) as D. fold old in D. tauto.
  - destruct j as [|j].
    + destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & X & _).
      discriminate (Retire.unique _ _ _ _ _ (proj1 (proj2 E)) X).
    + pose proof (MatchReplay.exact_word _ _ _ _ i (DutEdge.previous _ _ _ _ L)
        (proj1 (Slots.on_trace _ _ _ _ L))) as X.
      change (NoWrite.insn old i = MatchReplay.dispatched snapshots (S j) i) in X.
      now rewrite X.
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
  exact (PclenDecodeNext.reduce _ _ _ _ L E A R I (proj1 (equivalent _ _ _ _ L E M) N)).
Qed.
End PclenDispatch.
