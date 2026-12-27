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
Module PclenDecodeNext.
Definition route (init:Prop) snapshots j old st i :=
  if CsrIrq.taken old || CsrIrq.synchronous old then IrqPolicy.paths old st i
  else if negb (word old 89879 =? 0) then Redirect.chosen old = NpcNextControl.successor old st i
  else if Npc.ctl old i then NpcNextProducer.aligned snapshots j old st i
  else sequential st (NoWrite.insn old i) /\ init.
Definition paths env snapshots j old st i :=
  route (PclenSharedNext.fallback env snapshots j i) snapshots j old st i.
Definition clean snapshots j old st i := route True snapshots j old st i.
Lemma shared env snapshots j old st i k :
  MatchSource.provenance_at env snapshots j i = MatchFront.Sent k ->
  clean snapshots j old st i -> paths env snapshots j old st i.
Proof.
  intro T. unfold paths,clean,PclenSharedNext.fallback. rewrite T. auto.
Qed.
Theorem equivalent seed env snapshots j :
  DutTrace.legal seed env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let old := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) old i ->
  IrqPolicy.arbitration old st -> ModeNextPolicy.route old st i ->
  (CsrIrq.taken old = false -> PhysicalChecker.matching old st i) ->
  (paths env snapshots j old st i <-> PclenSharedNext.paths env snapshots j old st i).
Proof.
  intros L st old i E A R I. unfold paths,route,PclenSharedNext.paths,PclenSharedNext.route.
  destruct (CsrIrq.taken old) eqn:T;[reflexivity|].
  destruct (CsrIrq.synchronous old) eqn:S;[reflexivity|].
  destruct (word old 89879 =? 0) eqn:Z0;[|reflexivity].
  destruct (Npc.ctl old i);[reflexivity|].
  pose proof (decoded _ _ _ _ L E A R (fun _ => I eq_refl) T S (proj1 (Z.eqb_eq _ _) Z0)) as D.
  fold st old i in D. cbn [orb negb]. rewrite D. reflexivity.
Qed.
Theorem reduce seed env snapshots j :
  DutTrace.legal seed env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let old := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) old i ->
  IrqPolicy.arbitration old st -> ModeNextPolicy.route old st i ->
  (CsrIrq.taken old = false -> PhysicalChecker.matching old st i) ->
  paths env snapshots j old st i -> IrqPolicy.paths old st i.
Proof.
  intros L st old i E A R I N.
  exact (PclenSharedNext.reduce _ _ _ _ L E A (proj1 (equivalent _ _ _ _ L E A R I) N)).
Qed.
End PclenDecodeNext.
