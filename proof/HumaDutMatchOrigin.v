From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchWrite HumaDutMatchRead HumaDutMatchHistory
  HumaDutLoadCore HumaDutLoadDecode HumaDutChecker HumaDutPriority LatestVisibleWrite.
Import LoadLogic MatchWrite MatchHistory.
Local Opaque rows.
Module MatchOrigin.
(* Select the dispatcher that populated this ROB entry. Newer writes to
   other slots remain unconstrained, and no facts about the overwritten
   prefix or the reset contents are needed. *)
Definition dispatch_origin (snapshots:nat->IFF) j i :=
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  (flag st 206619 = true \/ LoadDecode.accepted st = true) ->
  exists r newer e older,
    nth_error rows (Z.to_nat (MatchRead.robid prev i)) = Some r /\
    history snapshots j = (newer ++ e :: older)%list /\
    Forall (fun c => port r c = None) newer /\
    flag e PhysicalGuard.running = true /\ flag e (id (enable r)) = true /\
    pick e 32 (payload r) = FetchLine.instruction prev i.

Theorem matching start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) prev i ->
  dispatch_origin snapshots j i -> PhysicalChecker.matching prev st i.
Proof.
  intros L prev st i A O B.
  pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
  assert (Pos : j <> 0%nat).
  { intros ->. destruct A as [_ [R _]].
    destruct L as (m & ins & outs & rs & M & D & O1 & R1 & _ & Q & _).
    discriminate (Retire.unique _ _ _ _ _ R Q). }
  destruct (O B) as (r & newer & e & older & R & Hist & Quiet & Run & Fire & Link).
  assert (V : Capture.prior prev i instruction instruction_in =
      writer snapshots j (MatchRead.robid prev i)).
  { destruct j as [|k]; [contradiction|]. exact (on_trace _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I). }
  rewrite V. unfold writer.
  pose proof (nth_error_map (fun q => replay q snapshots j) (Z.to_nat (MatchRead.robid prev i)) rows) as K.
  fold prev in R. rewrite R in K. cbn [option_map] in K. rewrite (nth_error_nth _ _ 0 K).
  unfold replay. rewrite Hist, latest_skip by exact Quiet. cbn [latest].
  unfold port at 1. rewrite Run, Fire. exact Link.
Qed.
End MatchOrigin.
