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
 HumaDutSeqTotal HumaDutNpc HumaDutNpcNextOrigin HumaDutPclenFront HumaDutPclenHold HumaDutMatchFtqRead HumaDutPclenNext HumaDutPclenFifoOrigin.
Import Bus.
Module PclenFifoNext.
Definition paths snapshots j old st i :=
  if CsrIrq.taken old || CsrIrq.synchronous old then IrqPolicy.paths old st i
  else if negb (word old 89879 =? 0) then Redirect.chosen old = NpcNextControl.successor old st i
  else if Npc.ctl old i then NpcNextOrigin.aligned snapshots j old st i
  else SeqTotal.taken old st i = false /\ PclenFifoOrigin.source snapshots j i.
Theorem reduce seed env snapshots j :
  DutTrace.legal seed env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let old := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) old i ->
  IrqPolicy.arbitration old st -> paths snapshots j old st i -> IrqPolicy.paths old st i.
Proof.
  intros L st old i E C P. apply (PclenNext.reduce _ _ _ _ L E C).
  change (PclenNext.paths snapshots j old st i). unfold PclenNext.paths. unfold paths in P.
  destruct (CsrIrq.taken old || CsrIrq.synchronous old); [exact P|].
  destruct (negb (word old 89879 =? 0));[exact P|].
  destruct (Npc.ctl old i);[exact P|].
  exact (conj (proj1 P) (PclenFifoOrigin.recover _ _ _ _ _ (DutEdge.previous _ _ _ _ L)
    (proj1 (Slots.on_trace _ _ _ _ L)) (proj2 P))).
Qed.
End PclenFifoNext.
