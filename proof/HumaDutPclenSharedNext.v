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
Module PclenSharedNext.
(* Only arbitrary prehistory needs an independent initialization fact. *)
Definition fallback env snapshots j i :=
  match MatchSource.provenance_at env snapshots j i with
  | MatchFront.Sent _ => True
  | MatchFront.Prior _ => PclenFifoOrigin.source snapshots j i
  end.
Definition route (init:Prop) snapshots j old st i :=
  if CsrIrq.taken old || CsrIrq.synchronous old then IrqPolicy.paths old st i
  else if negb (word old 89879 =? 0) then Redirect.chosen old = NpcNextControl.successor old st i
  else if Npc.ctl old i then NpcNextProducer.aligned snapshots j old st i
  else SeqTotal.taken old st i = false /\ init.
Definition paths env snapshots j old st i :=
  route (fallback env snapshots j i) snapshots j old st i.
Definition clean snapshots j old st i :=
  if CsrIrq.taken old || CsrIrq.synchronous old then IrqPolicy.paths old st i
  else if negb (word old 89879 =? 0) then Redirect.chosen old = NpcNextControl.successor old st i
  else if Npc.ctl old i then NpcNextProducer.aligned snapshots j old st i
  else SeqTotal.taken old st i = false.
Lemma shared env snapshots j old st i k :
  MatchSource.provenance_at env snapshots j i = MatchFront.Sent k ->
  clean snapshots j old st i -> paths env snapshots j old st i.
Proof.
  intro T. unfold paths,route,clean,fallback. rewrite T.
  destruct (CsrIrq.taken old || CsrIrq.synchronous old);[auto|].
  destruct (negb (word old 89879 =? 0));[auto|]. destruct (Npc.ctl old i);auto.
Qed.
Lemma recover env snapshots j old st i :
  paths env snapshots j old st i -> NpcNextFifo.paths snapshots j old st i.
Proof.
  unfold NpcNextFifo.paths,paths,route.
  destruct (CsrIrq.taken old || CsrIrq.synchronous old);[auto|].
  destruct (negb (word old 89879 =? 0));[auto|]. destruct (Npc.ctl old i);[auto|].
  intros [T F]. split;[exact T|]. unfold fallback in F.
  destruct (MatchSource.provenance_at env snapshots j i) eqn:P;[exact F|].
  exact (PclenShared.sent _ _ _ _ _ P).
Qed.
Theorem reduce start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let old := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) old i ->
  IrqPolicy.arbitration old st -> paths env snapshots j old st i -> IrqPolicy.paths old st i.
Proof.
  intros L st old i E C P. exact (NpcNextFifo.reduce _ _ _ _ L E C (recover _ _ _ _ _ _ P)).
Qed.
End PclenSharedNext.
