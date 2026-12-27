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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPc.
From Huma Require Import HumaDutTrapLogic HumaDutIrqTarget HumaDutTrapPriority HumaDutWbBase.
From Huma Require Import HumaCsr HumaCsrChecker HumaDutCauseCode HumaDutIrqEnabled
  HumaDutIrqAllow HumaDutIrqCandidates HumaDutIrqPack HumaDutIrqDeleg HumaDutEdge.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutIrqWinner HumaDutPriority HumaDutRetire.
Module IrqWindow.
Definition two a b := join 2 1 (node a) (node b).
Definition four a b c e := join 4 2 (two a b) (two c e).
Definition mask := join 8 4 (four 58581 58580 58579 58578) (four 58577 58576 58575 58468).
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Definition known w e := exists x, ev d st e = value w x.
Lemma leaf k p n : located p n k 1 -> known 1 (node k).
Proof. intro A. exists (Z.b2z (flag st k)). exact (tap_bit d st H k p n A). Qed.
Lemma cat w n a b : 0<w -> 0<n<2^32 ->
  known w a -> known n b -> known (w+n) (join (w+n) n a b).
Proof. intros W N [x X] [y Y]. eexists. exact (join_value d st w n a b x y W N X Y). Qed.
Lemma vector : known 8 mask.
Proof.
  unfold mask,four,two.
  apply (cat 4 4);[lia|lia| |]. all:
    apply (cat 2 2);[lia|lia| |].
  all: apply (cat 1 1);[lia|lia| |].
  - apply (leaf _ 288 227);vm_compute;split;reflexivity.
  - apply (leaf _ 288 225);vm_compute;split;reflexivity.
  - apply (leaf _ 288 223);vm_compute;split;reflexivity.
  - apply (leaf _ 288 221);vm_compute;split;reflexivity.
  - apply (leaf _ 288 219);vm_compute;split;reflexivity.
  - apply (leaf _ 288 217);vm_compute;split;reflexivity.
  - apply (leaf _ 288 215);vm_compute;split;reflexivity.
  - apply (leaf _ 278 657);vm_compute;split;reflexivity.
Qed.
Lemma blocked : flag st 58457 = false -> word st 58583 = 0.
Proof.
  intro F.
  pose proof (tap_bit d st H 58457 32 477 ltac:(vm_compute;split;reflexivity)) as A. rewrite F in A.
  pose proof (CsrIrq.land d st H 58459 121 366 58457 58458 _ _ ltac:(vm_compute;reflexivity) A
    (tap_bit d st H 58458 118 382 ltac:(vm_compute;split;reflexivity))) as X.
  pose proof (CsrIrq.land d st H 58449 277 91 58459 58446 _ _ ltac:(vm_compute;reflexivity) X
    (tap_bit d st H 58446 270 420 ltac:(vm_compute;split;reflexivity))) as Y.
  pose proof (CsrIrq.land d st H 58450 278 655 58449 58191 _ _ ltac:(vm_compute;reflexivity) Y
    (tap_bit d st H 58191 218 274 ltac:(vm_compute;split;reflexivity))) as Z.
  pose proof (CsrIrq.land d st H 58453 279 522 58450 58452 _ _ ltac:(vm_compute;reflexivity) Z
    (tap_bit d st H 58452 251 77 ltac:(vm_compute;split;reflexivity))) as U.
  pose proof (proj1 (CsrIrq.actual d st H)) as I. unfold CsrIrq.taken in I. rewrite F in I.
  pose proof (CsrIrq.lor d st H 58454 286 41 58447 58453 _ _ ltac:(vm_compute;reflexivity) I U) as J.
  pose proof (CsrIrq.land d st H 58461 278 656 58459 58460 _ _ ltac:(vm_compute;reflexivity) X
    (tap_bit d st H 58460 277 92 ltac:(vm_compute;split;reflexivity))) as G.
  change (PhysicalGuard.read d st 58461 false) in G.
  assert (B : rd d st 58582 = value 8 0).
  { destruct vector as [x V].
    apply (compute _ _ H 58582 8 295 230 (VExprCond (node 58461) mask (RV.lit 8 0)) _
      ltac:(vm_compute;reflexivity)).
    apply resize_same;[lia|lia|].
    unfold ev,node. cbn [evalExpr]. unfold ev in V. unfold PhysicalGuard.read in G.
    rewrite G,V. reflexivity. }
  assert (O : good d st 8 (RV.lit 8 1) 1) by (split;[lia|reflexivity]).
  assert (N : good d st 8 (node 58582) 0) by (split;[lia|exact B]).
  change (PhysicalGuard.read d st 58454 false) in J.
  pose proof (proj2 (mux d st H 58583 296 549 8 58454 (RV.lit 8 1) (node 58582) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) J O N)) as R.
  unfold word. rewrite (WbBase.observed_pin _ _ _ _ _ R). reflexivity.
Qed.
End Circuit.
Theorem event start env snapshots j i :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in
  Priority.event (env j) (env (S j)) old i ->
  IrqDeleg.valid old /\ IrqWinner.open_window old.
Proof.
  intros L old [_ [R V]]. pose proof (DutEdge.previous _ _ _ _ L) as K.
  split.
  - destruct j as [|j].
    + destruct K as (m & ins & outs & rows & M & I & O & Q & B & X & P).
      discriminate (Retire.unique _ _ _ _ _ R X).
    + exact (IrqDeleg.reachable _ _ _ _ K).
  - destruct (Frame.at_edge _ _ _ _ K) as [d H].
    unfold IrqWinner.open_window. destruct (flag old 58457) eqn:T;[reflexivity|].
    unfold EdgeRetire.rob_valid in V. rewrite (blocked d old H T) in V.
    apply Z.eqb_eq in V. rewrite Reclaim.extract,Z.bits_0 in V by lia. discriminate V.
Qed.
End IrqWindow.
