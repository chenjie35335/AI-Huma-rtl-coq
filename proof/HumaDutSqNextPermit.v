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
From Huma Require Import HumaDutRetire HumaDutSqNormal HumaDutSqNextControl HumaDutSqNextWb.
Import SqNextControl SqNextWb.
Module SqNextPermit.
(* Reconstruct the control fields only from the allocation, STA, P1
   commit and SC resolution inputs, respecting concurrent updates. *)
Fixpoint controls (s:nat -> IFF) j q :=
  match j with
  | O => state (fst (s O)) q
  | S k => next (fst (s k)) q (controls s k q)
  end.
(* Completion and committed bits additionally clear on reset. The
   recurrence includes only pulses since the most recent reset or reuse. *)
Fixpoint seen (pulse:State -> Z -> bool) (s:nat -> IFF) j q :=
  match j with
  | O => false
  | S k => let st := fst (s k) in live st q && (pulse st q || seen pulse s k q)
  end.
Lemma initial_reset start env snapshots :
  DutTrace.legal start env snapshots O ->
  flag (fst (snapshots O)) PhysicalGuard.running = false.
Proof.
  intro L. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A D]]].
  destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & R & _).
  pose proof (Retire.reset_path d _ false H (eq_trans (A _ _ _ Retire.reset_row) (proj2 R))) as Z.
  unfold flag,word. rewrite (proj2 Z). reflexivity.
Qed.
Lemma reconstruction start env snapshots j q :
  DutTrace.legal start env snapshots j -> 0<=q<64 ->
  let st := fst (snapshots j) in
  state st q = controls snapshots j q /\
  (j <> O -> wbd st q = seen completed snapshots j q /\
             SqNextWb.committed st q = seen commit snapshots j q).
Proof.
  intros L Q. induction j as [|j IH];[split;[reflexivity|congruence]|].
  pose proof (DutEdge.previous _ _ _ _ L) as E.
  destruct (IH E) as [X Y].
  destruct (SqNextWb.on_trace _ _ _ _ q L Q) as [W C].
  split.
  - rewrite (SqNextControl.on_trace _ _ _ _ _ L Q),X. reflexivity.
  - intro N. rewrite W,C. cbn [seen]. destruct j as [|j].
    + unfold live. rewrite (initial_reset _ _ _ E). split;reflexivity.
    + destruct (Y ltac:(discriminate)) as [U V].
      rewrite U,V,(orb_comm (seen completed _ _ _)),(orb_comm (seen commit _ _ _)). split;reflexivity.
Qed.
Definition written (s:nat -> IFF) j q :=
  match j with O => wbd (fst (s O)) q | S _ => seen completed s j q end.
Definition owned (s:nat -> IFF) j i :=
  let st := fst (s j) in
  forall k, (k <= i)%nat -> rob_store st k = true ->
    qid st k = position st k /\ written s j (qid st k) = true.
Definition open_slot x := suppressed x = false /\ (sc x = false \/ passed x = true).
Definition contract snapshots j i :=
  let q := qid (fst (snapshots j)) i in
  owned snapshots j i /\ open_slot (controls snapshots j q).
Lemma all_stores st n :
  before st n = true <->
  forall k, (k<n)%nat -> rob_store st k = true ->
    qid st k = position st k /\ wbd st (qid st k) = true.
Proof.
  induction n as [|n IH];[split;[intros;lia|reflexivity]|].
  rewrite SqPrefix.group,andb_true_iff,IH. unfold complete,aligned.
  split.
  - intros [P T] k N S. destruct (Nat.eq_dec k n) as [->|D];[|exact (P k ltac:(lia) S)].
    rewrite S in T. cbn [negb orb] in T. now rewrite andb_true_iff,Z.eqb_eq in T;destruct T;split.
  - intro A. split;[intros k N;apply A;lia|].
    destruct (rob_store st n) eqn:R;[|reflexivity].
    destruct (A n ltac:(lia) R) as [M W]. now rewrite M,Z.eqb_refl,<-M,W.
Qed.
Theorem on_trace start env snapshots j i :
  DutTrace.legal start env snapshots j -> (i<8)%nat ->
  let st := fst (snapshots j) in let q := qid st i in
  contract snapshots j i <->
  SqNormal.ownership st i /\ inhibit st q = false /\ (lrsc st q = false \/ sc_pass st q = true).
Proof.
  intros L I st q.
  assert (B : forall k, (k<8)%nat -> 0<=qid st k<64).
  { intros k K. exact (proj1 (StqTrace.on_trace _ _ _ _ _ L K)). }
  assert (W : forall k, (k<8)%nat -> written snapshots j (qid st k) = wbd st (qid st k)).
  { intros k K. pose proof (proj2 (reconstruction _ _ _ _ _ L (B k K))) as M.
    destruct j;[reflexivity|exact (eq_sym (proj1 (M ltac:(discriminate))))]. }
  unfold contract,SqNormal.ownership,owned. cbv zeta. fold st.
  assert (M : open_slot (controls snapshots j (qid st i)) <-> inhibit st q = false /\ (lrsc st q = false \/ sc_pass st q = true)).
  { rewrite <- (proj1 (reconstruction _ _ _ _ _ L (B i I))). reflexivity. }
  rewrite all_stores.
  split.
  - intros [A X]. split;[|exact (proj1 M X)]. intros k N R. rewrite <- (W k ltac:(lia)). apply A;auto;lia.
  - intros [A X]. split;[|exact (proj2 M X)]. intros k N R. rewrite (W k ltac:(lia)). apply A;auto;lia.
Qed.
End SqNextPermit.
