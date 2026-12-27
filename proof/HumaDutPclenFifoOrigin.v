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
From Huma Require Import HumaDutMatchFtqLogic HumaDutMatchFtqEdge.
Import LoadLogic MatchFtqBus.
From Huma Require Import HumaDutArbBus HumaDutStqWrite.
Import ArbBus.
From Huma Require Import HumaDutPclenFifoData.
Import PclenFifoData.
From Huma Require Import HumaDutPclenFifoRead HumaDutPclenFifoMask.
Import PclenFifoRead PclenFifoMask.
From Huma Require Import HumaDutStq HumaDutNpc HumaDutPclenRead HumaDutPclenFifoBus HumaDutPclenFront HumaDutPclenHold HumaDutMatchFtqRead HumaDutMatchReplay.
Import PclenFifoBus MatchReplay.
From Huma Require Import HumaDutPclenFifoEdge HumaDutMatchFtqOrigin HumaDutNpcNextHistory.
Import PclenFifoEdge PclenFront MatchFtqRead.
Module PclenFifoOrigin.
(* A control-only origin certificate. Neither unreset memory is
   constrained before a write. Zero literals, the reset value and
   all data-path equalities are supplied by circuit lemmas. *)
Fixpoint ready (snapshots:nat->IFF) j : Prop :=
  let curr := at_cycle snapshots j in
  if live curr then bypass curr = false -> initialized snapshots j (head curr)
  else match j with
    | O => False
    | S k => flag (at_cycle snapshots k) 2 = true -> ready snapshots k
    end.
Fixpoint allocated snapshots j q : Prop :=
  match j with
  | O => False
  | S k => if MatchFtqEdge.writes (at_cycle snapshots k) q
           then ready snapshots k else allocated snapshots k q
  end.
Definition source snapshots j i :=
  allocated snapshots j (ftq (at_cycle snapshots j) i).
Lemma latest snapshots j q : allocated snapshots j q ->
  exists h, MatchFtqOrigin.last_write snapshots j q h /\ ready snapshots h.
Proof.
  induction j as [|j IH];[contradiction|]. cbn [allocated].
  destruct (MatchFtqEdge.writes (at_cycle snapshots j) q) eqn:W.
  - intro R. exists j. split;[|exact R]. split;[lia|]. split;[exact W|]. intros;lia.
  - intro A. destruct (IH A) as (h & (B & C & D) & E).
    exists h. split;[|exact E]. split;[lia|]. split;[exact C|]. intros k K.
    destruct (Nat.eq_dec k j) as [->|N];[exact W|apply D;lia].
Qed.
Lemma initialized_hold seed env snapshots j l :
  DutTrace.legal seed env snapshots j -> 0<=l<8 ->
  ready snapshots j -> PclenHold.origin snapshots j l.
Proof.
  intros L B. induction j as [|j IH];cbn [ready PclenHold.origin].
  - destruct (live (at_cycle snapshots 0));[|contradiction].
    intros R X. exact (PclenFifoEdge.fifo _ _ _ _ _ L B (R X)).
  - destruct (live (at_cycle snapshots (S j))).
    + intros R X. exact (PclenFifoEdge.fifo _ _ _ _ _ L B (R X)).
    + intros R X. exact (IH (DutEdge.previous _ _ _ _ L) (R X)).
Qed.
Theorem recover seed env snapshots j i :
  DutTrace.legal seed env snapshots j -> (i<8)%nat ->
  source snapshots j i -> PclenHold.source snapshots j i.
Proof.
  intros L I A. destruct (latest _ _ _ A) as [h [W R]]. exists h. split;[exact W|].
  destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
  pose proof (proj1 (proj2 (PclenRead.read d _ _ H U I))) as B.
  destruct j; [destruct W as [W _];lia|].
  exact (initialized_hold _ _ _ _ _
    (NpcNextHistory.earlier _ _ _ _ h L ltac:(destruct W as [W _];lia)) B R).
Qed.
Theorem fixed seed env snapshots j i :
  DutTrace.legal seed env snapshots j -> (i<8)%nat ->
  source snapshots j i -> word (at_cycle snapshots j) (Npc.rvc i) = 0.
Proof.
  intros L I A. exact (PclenHold.fixed _ _ _ _ _ L I (recover _ _ _ _ _ L I A)).
Qed.
End PclenFifoOrigin.
