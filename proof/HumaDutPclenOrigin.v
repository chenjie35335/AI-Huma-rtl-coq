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
From Huma Require Import HumaDutStqPack HumaDutLoadCore.
Import StqPack.
From Huma Require Import HumaDutMatchPort HumaDutPclenBank HumaDutNpc HumaDutMatchFtqRead HumaDutStq.
Import MatchPort PclenBank MatchFtqRead.
From Huma Require Import HumaDutPclenRead HumaDutStqUpdate HumaDutMatchFtqLatch.
From Huma Require Import HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutLoadAddress HumaDutPclenLatch.
Import LoadLogic MatchFtqBus.
From Huma Require Import HumaDutMatchFtqEdge HumaDutPclenMask HumaDutPclenBus.
Import MatchFtqMask MatchFtqEdge PclenRead PclenLatch PclenBus.
From Huma Require Import HumaDutPclenEdge HumaDutMatchFtqOrigin HumaDutMatchReplay.
Import MatchReplay MatchFtqOrigin.
Module PclenOrigin.
(* No reset assumption on either FTQ array. Use the same last writer
   as the instruction path, with the same physical tag and offset. *)
Theorem latest_row seed env snapshots j q h :
  DutTrace.legal seed env snapshots j -> 0<=q<64 -> last_write snapshots j q h ->
  row (at_cycle snapshots j) q = payload (at_cycle snapshots h).
Proof.
  intros L Q. induction j as [|j IH];intros [A [B C]];[lia|].
  unfold at_cycle. rewrite (PclenEdge.edge _ _ _ _ _ L Q).
  destruct (Nat.eq_dec h j) as [->|D];[unfold at_cycle in B;now rewrite B|].
  unfold at_cycle in C. rewrite (C j ltac:(lia)). apply IH; [exact (DutEdge.previous _ _ _ _ L)|].
  split;[lia|]. split;[exact B|]. intros. apply C. lia.
Qed.
Theorem joint seed env snapshots j i h :
  DutTrace.legal seed env snapshots j -> (i<8)%nat ->
  let old := at_cycle snapshots j in let src := at_cycle snapshots h in
  last_write snapshots j (ftq old i) h ->
  FetchLine.instruction old i = incoming src (lane old i) /\
  word old (Npc.rvc i) = lane_bit (payload src) (lane old i).
Proof.
  intros L I old src W. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
  destruct (PclenRead.read d old i H U I) as [Q [A R]].
  split.
  - rewrite (proj2 (proj2 (MatchFtqRead.read d old i H U I))). unfold instruction.
    exact (eq_trans (MatchFtqOrigin.replay _ _ _ _ _ _ L Q A)
      (MatchFtqOrigin.latest _ _ _ _ _ W)).
  - rewrite R. unfold old at 1. now rewrite (latest_row _ _ _ _ _ _ L Q W).
Qed.
Definition rv32 snapshots j i :=
  let old := at_cycle snapshots j in
  exists h, last_write snapshots j (ftq old i) h /\
    lane_bit (payload (at_cycle snapshots h)) (lane old i) = 0.
Theorem fixed seed env snapshots j i :
  DutTrace.legal seed env snapshots j -> (i<8)%nat ->
  rv32 snapshots j i -> word (at_cycle snapshots j) (Npc.rvc i) = 0.
Proof.
  intros L I (h & W & X). exact (eq_trans (proj2 (joint _ _ _ _ _ _ L I W)) X).
Qed.
End PclenOrigin.
