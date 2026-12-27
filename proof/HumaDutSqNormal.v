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
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
Module SqNormal.
(* On RV32IM, non-trapping SB/SH/SW decode to ITYPE_STORE. For other
   instructions, exclude a modifying AMO only when the ROB classifies
   the entry as atomic. LR is not counted as a store by the queue. *)
Definition decode_ok prev st i :=
  (Npc.ty prev i =? 6) = stores (raw_key st i) /\
  (Npc.ty prev i = 18 -> pick prev 5 (Npc.rob i 68) = 2).
(* Every store through the retired slot must own the next ring position
   and have completed writeback. Earlier nonstores may use any qid. *)
Definition ownership prev i := before prev (S i) = true.
Definition contract snapshots j i :=
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let q := qid prev i in let w := bits (raw_key st i) in
  decode_ok prev st i /\
  (Npc.ty prev i = 6 ->
    (i = 0%nat -> RobFlags.on prev i 5 = false) /\
    ownership prev i /\ inhibit prev q = false /\
    (lrsc prev q = false \/ sc_pass prev q = true) /\
    replayed snapshots j q 12 32 pa_in = LoadAddress.address st /\
    HumaStore.width (replayed snapshots j q 6 2 func_in) = w /\
    replayed snapshots j q 2 32 data_in mod 2^w = source st i rs2_data mod 2^w).
Lemma decoded prev st i : EdgeRetire.rob_valid prev i = 1 -> decode_ok prev st i ->
  rob_store prev i = stores (raw_key st i).
Proof.
  intros V [D A]. unfold rob_store,is_store. cbn [retire kind amo]. rewrite V,D.
  destruct (Npc.ty prev i =? 18) eqn:F;[|now rewrite orb_false_r].
  apply Z.eqb_eq in F. rewrite (A F). now rewrite orb_false_r.
Qed.
Theorem refine start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  let prev := fst (snapshots j) in EdgeRetire.rob_valid prev i = 1 ->
  LdEnable.trap prev = false -> contract snapshots j i -> Upstream.stores_ok snapshots j i.
Proof.
  intros L N prev V T. set (st:=fst (snapshots (S j))).
  unfold contract,Upstream.stores_ok. cbn zeta.
  unfold IFW in prev,st. fold prev st. intros [D K].
  pose proof (decoded prev st i V D) as R.
  destruct (stores (raw_key st i)) eqn:F.
  - assert (Ty : Npc.ty prev i = 6) by (apply Z.eqb_eq;exact (eq_trans (proj1 D) F)).
    destruct (K Ty) as (P & O & I & C & Payload).
    destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
    pose proof (SqFlush.no_flush d prev H i N V T Ty P) as U.
    split;[unfold committing;now rewrite U,R|]. intro.
    split;[|exact Payload].
    unfold ownership in O. rewrite SqPrefix.group,R in O. cbn [negb orb] in O.
    unfold permitted. rewrite (SqPrefix.ready_eq d prev H i N),I.
    apply andb_true_iff in O as [B A]. rewrite (andb_comm (aligned prev i)),A,B.
    destruct C as [-> | ->];[reflexivity|now rewrite orb_true_r].
  - split;[unfold committing;now rewrite R|discriminate].
Qed.
End SqNormal.
Print Assumptions SqNormal.refine.
