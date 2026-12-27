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
Module PclenFifoEdge.
Local Opaque data regs.
Lemma mask_bit t q i : 0<=t<8 -> 0<=q<8 -> 0<=i<1151 ->
  Z.testbit (Z.shiftl (Z.ones 1151) (ofs t)) (i+ofs q) = (q =? t).
Proof.
  intros T Q I. unfold ofs. destruct (q =? t) eqn:B.
  - apply Z.eqb_eq in B. rewrite Z.shiftl_spec,Z.ones_spec_low by lia. reflexivity.
  - apply Z.eqb_neq in B. destruct (Z_lt_ge_dec q t).
    + rewrite Z.shiftl_spec,Z.ones_spec_high by lia. reflexivity.
    + rewrite Z.shiftl_spec_low by lia. reflexivity.
Qed.
Definition compressed st q l := Z.testbit (entry st q) (257+l).
Lemma bus_bit d st q l : observed d st -> 0<=q<8 -> 0<=l<8 ->
  Z.testbit (updated st) (257+l+ofs q) =
  if put st q then false else compressed st q l.
Proof.
  intros H Q L. destruct (shape _ _ H) as [T M].
  assert (R:0<=257+l+ofs q<9208) by (unfold ofs;lia).
  unfold updated,put,compressed. destruct (en st);[|exact (old_bit _ _ _ _ H Q L)].
  unfold changed. rewrite Z.lor_spec,!Z.land_spec,MatchFtqEdge.invert_bit by lia.
  rewrite M,(mask_bit _ _ (257+l) T Q ltac:(lia)),(old_bit _ _ _ _ H Q L),(new_bit _ _ _ _ H Q L).
  destruct (q =? tail st);reflexivity.
Qed.
Theorem edge seed env snapshots j q l :
  DutTrace.legal seed env snapshots (S j) -> 0<=q<8 -> 0<=l<8 ->
  let st := at_cycle snapshots j in
  compressed (at_cycle snapshots (S j)) q l = if put st q then false else compressed st q l.
Proof.
  intros T Q L st. destruct (DutEdge.at_edge _ _ _ _ T) as [d [H U]].
  pose proof (Capture.capture _ _ _ H U _ _ _ (ff q Q)) as E.
  change (entry (at_cycle snapshots (S j)) q = StqWrite.cut (word st 276704) (ofs q) 1151) in E.
  unfold compressed at 1. rewrite E,cut by (unfold ofs;lia).
  rewrite (bus d st H). exact (bus_bit d st q l H Q L).
Qed.
(* Once a row has received a packet all subsequent writes keep all
   eight RVC lanes low, even if it wraps, drops or is later flushed. *)
Definition initialized snapshots j q :=
  exists k, (k<j)%nat /\ put (at_cycle snapshots k) q = true.
Theorem clear seed env snapshots j q l :
  DutTrace.legal seed env snapshots j -> 0<=q<8 -> 0<=l<8 ->
  initialized snapshots j q -> compressed (at_cycle snapshots j) q l = false.
Proof.
  intros T Q L. induction j as [|j IH];intros (k & K & W);[lia|].
  rewrite (edge _ _ _ _ _ _ T Q L). destruct (put (at_cycle snapshots j) q) eqn:P;[reflexivity|].
  apply IH; [exact (DutEdge.previous _ _ _ _ T)|].
  exists k. split;[|exact W]. destruct (Nat.eq_dec k j) as [->|N];[congruence|lia].
Qed.
Theorem fifo seed env snapshots j l :
  DutTrace.legal seed env snapshots j -> 0<=l<8 ->
  let st := at_cycle snapshots j in
  initialized snapshots j (head st) -> PclenFront.fifo st l = 0.
Proof.
  intros T L st A. destruct (Stq.on_trace _ _ _ _ T) as [d [H U]].
  destruct (PclenFifoRead.read d st H U) as [Q R].
  pose proof (clear _ _ _ _ _ _ T Q L A) as F. unfold compressed in F.
  unfold PclenFront.fifo. rewrite R,bitSlice_alt by lia. unfold bitSlice'.
  replace (257+l+1-(257+l)) with 1 by lia. rewrite <- Z.shiftr_div_pow2 by lia.
  rewrite <- Z.bit0_mod,Z.shiftr_spec,Z.add_0_l by lia. fold st in F. now rewrite F.
Qed.
End PclenFifoEdge.
