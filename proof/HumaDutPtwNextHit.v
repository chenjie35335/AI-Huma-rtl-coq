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
Module PtwHit.
Definition before st := word st 177461.
Definition request st := word st 271571.
Definition granted_id st := word st 271578.
Definition returned_id st := word st 271574.
Definition valid st := flag st 177390.
Definition phase st := if grant st then
  if before st =? 1 then 2 else if before st =? 3 then 4 else before st
  else before st.
Definition match_id st := returned_id st =? (if grant st then granted_id st else request st).
Definition active st := valid st && ((phase st =? 2) || (phase st =? 4)) && match_id st.

Section Decode.
Variables d st : State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation B := (PhysicalGuard.read d st).
Local Notation G w e x := (good d st w e x).
Lemma equal k p0 n w e f x y :
  row_at cells p0 n = Some (assignment k 1 (VExprBinOp VBinEq e f)) ->
  G w e x -> G w f y -> B k (x =? y).
Proof.
  intros T [X A] [Y C]. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in A,C. rewrite A,C.
  change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((x mod 2^w) =? (y mod 2^w))))) =
    value 1 (Z.b2z (x =? y))).
  rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y). destruct (x =? y); reflexivity.
Qed.
Lemma grant_read : B 177408 (grant st).
Proof. exact (tap_bit _ _ H 177408 809 224 ltac:(vm_compute;auto)). Qed.
Lemma id_match : B 177478 (match_id st).
Proof.
  pose proof (LoadLogic.mux _ _ H 328492 809 572 4 177408 (node 271578) (node 271571) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) grant_read
    (PhysicalPc.get _ _ H 271578 4 874 326 ltac:(vm_compute;auto))
    (PhysicalPc.get _ _ H 271571 4 874 319 ltac:(vm_compute;auto))) as C.
  exact (equal 177478 810 73 4 (node 271574) (node 328492) _ _
    ltac:(vm_compute;reflexivity)
    (PhysicalPc.get _ _ H 271574 4 874 322 ltac:(vm_compute;auto)) C).
Qed.
Lemma source : G 3 (node 177461) (before st).
Proof. exact (PhysicalPc.get _ _ H 177461 3 807 396 ltac:(vm_compute;auto)). Qed.
Lemma root_read : B 177473 (before st =? 1).
Proof.
  exact (equal 177473 807 424 3 (node 177461) (RV.lit 3 1) _ 1
    ltac:(vm_compute;reflexivity) source ltac:(split;[lia|reflexivity])).
Qed.
Lemma lower_read : B 177474 (before st =? 3).
Proof.
  exact (equal 177474 807 425 3 (node 177461) (RV.lit 3 3) _ 3
    ltac:(vm_compute;reflexivity) source ltac:(split;[lia|reflexivity])).
Qed.
Lemma granted_phase : G 3 (node 328493) (phase st).
Proof.
  pose proof grant_read as T.
  pose proof root_read as A.
  assert (Last: row_at cells 811 92 = Some (assignment 328493 3
    (VExprCond (node 177408) (node 328491) (node 177461)))) by (vm_compute;reflexivity).
  unfold phase. destruct (grant st).
  - assert (Mid: row_at cells 810 72 = Some (assignment 328490 3
      (VExprCond (node 177473) (RV.lit 3 2) (node 328489)))) by (vm_compute;reflexivity).
    assert (V:G 3 (node 328490) (if before st =? 1 then 2 else if before st =? 3 then 4 else before st)).
    { destruct (before st =? 1).
      - exact (LoadLogic.mux _ _ H _ _ _ _ 177473 (RV.lit 3 2) (node 328489) true 2 _ Mid
          ltac:(lia) A ltac:(split;[lia|reflexivity])
          (PhysicalPc.get _ _ H 328489 3 809 571 ltac:(vm_compute;auto))).
      - pose proof (LoadLogic.mux _ _ H 328487 808 67 3 177474 (RV.lit 3 4) (node 177461) _ 4 _
          ltac:(vm_compute;reflexivity) ltac:(lia) lower_read ltac:(split;[lia|reflexivity]) source) as C.
        destruct (inactive _ _ H U 328488 808 227 177473 381105 328487 509 3 _
          ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) A C) as [W X].
        pose proof (mux_value _ _ H 328489 3 809 571 (node 177408) 328488 381106 _
          ltac:(vm_compute;reflexivity) ltac:(lia) W T X
          (U 381106 8%nat 510%nat ltac:(vm_compute;reflexivity))) as Y.
        exact (LoadLogic.mux _ _ H _ _ _ _ 177473 (RV.lit 3 2) (node 328489) false 2 _ Mid
          ltac:(lia) A ltac:(split;[lia|reflexivity]) (conj W Y)). }
    destruct V as [W V].
    pose proof (mux_value _ _ H 328491 3 811 2 (node 177408) 328490 381107 _
      ltac:(vm_compute;reflexivity) ltac:(lia) W T V
      (U 381107 8%nat 511%nat ltac:(vm_compute;reflexivity))) as X.
    exact (LoadLogic.mux _ _ H _ _ _ _ 177408 (node 328491) (node 177461) true _ _
      Last ltac:(lia) T (conj W X) source).
  - exact (LoadLogic.mux _ _ H _ _ _ _ 177408 (node 328491) (node 177461) false _ _
      Last ltac:(lia) T (PhysicalPc.get _ _ H 328491 3 811 2 ltac:(vm_compute;auto)) source).
Qed.
Lemma first_wait : B 177480 (phase st =? 2).
Proof.
  exact (equal 177480 811 244 3 (node 328493) (RV.lit 3 2) _ 2
    ltac:(vm_compute;reflexivity) granted_phase ltac:(split;[lia|reflexivity])).
Qed.
Lemma matched : hit st = active st.
Proof.
  pose proof (equal 177475 811 243 3 (node 328493) (RV.lit 3 4) _ 4
    ltac:(vm_compute;reflexivity) granted_phase ltac:(split;[lia|reflexivity])) as C.
  pose proof (lor _ _ H 177476 811 335 (node 177480) (node 177475) _ _
    ltac:(vm_compute;reflexivity) first_wait C) as A.
  pose proof (land _ _ H 177477 811 425 (node 177390) (node 177476) (valid st) _
    ltac:(vm_compute;reflexivity) (tap_bit _ _ H 177390 364 15 ltac:(vm_compute;auto)) A) as V.
  apply (ReadRoute.bit_value d st).
  exact (land _ _ H 177479 812 389 (node 177477) (node 177478) _ _
    ltac:(vm_compute;reflexivity) V id_match).
Qed.
Lemma level : word st 271569 = 0 -> top st = (phase st =? 2).
Proof.
  intro L. pose proof first_wait as T.
  pose proof (proj2 (PhysicalPc.get _ _ H 271569 1 874 317 ltac:(vm_compute;auto))) as V.
  rewrite L in V. apply (ReadRoute.bit_value d st).
  apply (compute d st H 177481 1 811 336
    (VExprCond (node 177480) (RV.lit 1 1) (node 271569)) _ ltac:(vm_compute;reflexivity)).
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in T.
  unfold rd in V. rewrite V,T. destruct (phase st =? 2);reflexivity.
Qed.
End Decode.
Theorem transaction start env snaps j :
  DutTrace.legal start env snaps (S j) ->
  let st := fst (snaps (S j)) in
  hit st = active st /\ top st = (phase st =? 2) /\
  go st = (valid st && (phase st =? 2) && match_id st && HumaWalkChecker.dut_descend (raw st)) /\
  l1 st = (before st =? 1) /\ l0 st = (before st =? 3).
Proof.
  intros L st. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]]. fold st in H,U.
  pose proof (matched _ _ H U) as X.
  pose proof (level _ _ H U (PtwLevel.bottom _ _ _ _ L)) as Y.
  destruct (decision _ _ H U) as [P G].
  split;[exact X|]. split;[exact Y|]. split.
  - rewrite G,P,X,Y. unfold active.
    destruct (valid st),(phase st =? 2),(phase st =? 4),(match_id st);reflexivity.
  - split; [exact (ReadRoute.bit_value _ _ _ _ (root_read _ _ H)) |
            exact (ReadRoute.bit_value _ _ _ _ (lower_read _ _ H))].
Qed.
End PtwHit.
