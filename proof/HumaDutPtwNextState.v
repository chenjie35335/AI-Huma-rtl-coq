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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
Module PtwState.
Definition state st := word st 271573.
Definition publish st := flag st 177501.
Definition flush st := flag st 177508.
Definition retry st := flag st 177395.
Definition start_walk st := flag st 177458.
Definition after_event st := if publish st then 0 else if go st then 3 else phase st.
Definition after_retry st := if retry st then
    if after_event st =? 2 then 1 else if after_event st =? 4 then 3 else after_event st
  else after_event st.
Definition next_state st := if flush st then 0 else after_retry st.
Section Logic.
Variables d st : State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation G k y := (good d st 3 (node k) y).
Local Notation B := (PhysicalGuard.read d st).
Lemma begin_cycle : before st = if start_walk st then 1 else state st.
Proof.
  pose proof (LoadLogic.mux d st H 177461 807 396 3 177458 (RV.lit 3 1) (node 271573)
    (start_walk st) 1 (state st) ltac:(vm_compute;reflexivity) ltac:(lia)
    (tap_bit _ _ H 177458 807 377 ltac:(vm_compute;auto)) ltac:(split;[lia|reflexivity])
    (PhysicalPc.get _ _ H 271573 3 874 321 ltac:(vm_compute;auto))) as [_ V].
  change (rd d st 177461 = value 3 (if start_walk st then 1 else state st)) in V.
  rewrite (proj1 (typed _ _ H 807 396 177461 3 ltac:(vm_compute;auto))) in V.
  unfold before,word. rewrite V. reflexivity.
Qed.
Lemma event_phase : G 328457 (after_event st).
Proof.
  pose proof (tap_bit _ _ H 177501 817 729 ltac:(vm_compute;auto)) as T.
  fold (publish st) in T. unfold after_event.
  assert (A:row_at cells 817 962 = Some (assignment 328457 3
    (VExprCond (node 177501) (RV.lit 3 0) (node 328456)))) by (vm_compute;reflexivity).
  destruct (publish st).
  - exact (LoadLogic.mux d st H _ _ _ 3 177501 (RV.lit 3 0) (node 328456) true 0 _
      A ltac:(lia) T ltac:(split;[lia|reflexivity])
      (PhysicalPc.get _ _ H 328456 3 817 811 ltac:(vm_compute;auto))).
  - pose proof (LoadLogic.mux d st H 328455 816 583 3 177502 (RV.lit 3 3) (node 328493)
      (go st) 3 _ ltac:(vm_compute;reflexivity) ltac:(lia)
      (tap_bit _ _ H 177502 816 220 ltac:(vm_compute;auto)) ltac:(split;[lia|reflexivity])
      (granted_phase d st H U)) as V.
    pose proof (inactive _ _ H U 328456 817 811 177501 381097 328455 501 3 _
      ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) T V) as X.
    exact (LoadLogic.mux d st H _ _ _ 3 177501 (RV.lit 3 0) (node 328456) false 0 _
      A ltac:(lia) T ltac:(split;[lia|reflexivity]) X).
Qed.
Lemma replay : G 328441 (after_retry st).
Proof.
  pose proof (tap_bit _ _ H 177395 382 149 ltac:(vm_compute;auto)) as T.
  fold (retry st) in T.
  pose proof (equal d st H 177504 818 139 3 (node 328457) (RV.lit 3 2) _ 2
    ltac:(vm_compute;reflexivity) event_phase ltac:(split;[lia|reflexivity])) as A.
  pose proof (equal d st H 177505 818 140 3 (node 328457) (RV.lit 3 4) _ 4
    ltac:(vm_compute;reflexivity) event_phase ltac:(split;[lia|reflexivity])) as L.
  assert (Last: row_at cells 819 411 = Some (assignment 328441 3
    (VExprCond (node 177395) (node 328440) (node 328457)))) by (vm_compute;reflexivity).
  unfold after_retry. destruct (retry st).
  - assert (Mid: row_at cells 819 99 = Some (assignment 328439 3
      (VExprCond (node 177504) (RV.lit 3 1) (node 328438)))) by (vm_compute;reflexivity).
    assert (V:G 328439 (if after_event st =? 2 then 1 else if after_event st =? 4 then 3 else after_event st)).
    { destruct (after_event st =? 2).
      - exact (LoadLogic.mux _ _ H _ _ _ _ 177504 (RV.lit 3 1) (node 328438) true 1 _ Mid
          ltac:(lia) A ltac:(split;[lia|reflexivity])
          (PhysicalPc.get _ _ H 328438 3 818 919 ltac:(vm_compute;auto))).
      - pose proof (LoadLogic.mux _ _ H 328436 818 433 3 177505 (RV.lit 3 3) (node 328457) _ 3 _
          ltac:(vm_compute;reflexivity) ltac:(lia) L ltac:(split;[lia|reflexivity]) event_phase) as C.
        destruct (inactive _ _ H U 328437 818 747 177504 381093 328436 497 3 _
          ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) A C) as [W X].
        pose proof (mux_value _ _ H 328438 3 818 919 (node 177395) 328437 381094 _
          ltac:(vm_compute;reflexivity) ltac:(lia) W T X
          (U 381094 8%nat 498%nat ltac:(vm_compute;reflexivity))) as Y.
        exact (LoadLogic.mux _ _ H _ _ _ _ 177504 (RV.lit 3 1) (node 328438) false 1 _ Mid
          ltac:(lia) A ltac:(split;[lia|reflexivity]) (conj W Y)). }
    destruct V as [W V].
    pose proof (mux_value _ _ H 328440 3 819 260 (node 177395) 328439 381095 _
      ltac:(vm_compute;reflexivity) ltac:(lia) W T V
      (U 381095 8%nat 499%nat ltac:(vm_compute;reflexivity))) as X.
    exact (LoadLogic.mux _ _ H _ _ _ _ 177395 (node 328440) (node 328457) true _ _
      Last ltac:(lia) T (conj W X) event_phase).
  - exact (LoadLogic.mux _ _ H _ _ _ _ 177395 (node 328440) (node 328457) false _ _
      Last ltac:(lia) T (PhysicalPc.get _ _ H 328440 3 819 260 ltac:(vm_compute;auto)) event_phase).
Qed.
Lemma invalidate : G 177509 (next_state st).
Proof.
  exact (LoadLogic.mux d st H 177509 819 865 3 177508 (RV.lit 3 0) (node 328441)
    (flush st) 0 _ ltac:(vm_compute;reflexivity) ltac:(lia)
    (tap_bit _ _ H 177508 819 714 ltac:(vm_compute;auto)) ltac:(split;[lia|reflexivity]) replay).
Qed.
End Logic.
End PtwState.
