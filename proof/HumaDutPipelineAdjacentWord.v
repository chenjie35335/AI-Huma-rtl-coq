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
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneTally HumaDutRobDoneFree HumaDutRobDoneCursor
 HumaDutWbBase.
From Huma Require Import HumaDutRobDoneDispatch HumaDutRobDoneEnqueue.
Module PipelineAdjacentWord.
Import RobDispatch RobTally RobFree.
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Local Notation G := (good d st).
Lemma select i p n e :
  row_at cells p n = Some (assignment (nth i destination 0) 8 (VExprBinOp VBinAdd (cat7 pointer) e)) ->
  G 8 e (tally (offer st) i) ->
  word st (nth i destination 0) = (tail st+tally (offer st) i) mod 256.
Proof.
  intros T X. destruct (RobDispatch.plus _ _ H _ _ _ _ _ _ _ T (tail_ok _ _ H) X) as [_ V].
  unfold word at 1. now rewrite (WbBase.observed_pin d st _ _ _ V).
Qed.
Theorem actual i : (i<8)%nat ->
  word st (nth i destination 0) = (tail st+tally (offer st) i) mod 256.
Proof.
  pose proof (select 0 42 137 (RV.lit 8 0) ltac:(vm_compute;reflexivity)
    ltac:(split;[cbn;lia|reflexivity])) as G0.
  pose proof (sum d st H (offer st) 0 (RV.lit 32 0) 220569 220570 17 239 32 ltac:(lia)
    ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(split;[cbn;lia|reflexivity])
    (offer_node d st H 0 220569 207 ltac:(lia) ltac:(vm_compute;reflexivity))) as A0.
  pose proof (select 1 67 427 (tap_expr 8 (low8 220570 17 239))
    ltac:(vm_compute;reflexivity) (small d st H 1 220570 17 239 ltac:(lia) ltac:(vm_compute;auto) A0)) as G1.
  pose proof (sum d st H (offer st) 1 (node 220570) 220574 220575 67 428 32 ltac:(lia)
    ltac:(lia) ltac:(vm_compute;reflexivity) A0
    (offer_node d st H 1 220574 208 ltac:(lia) ltac:(vm_compute;reflexivity))) as A1.
  pose proof (select 2 102 746 (tap_expr 8 (low8 220575 67 428))
    ltac:(vm_compute;reflexivity) (small d st H 2 220575 67 428 ltac:(lia) ltac:(vm_compute;auto) A1)) as G2.
  pose proof (sum d st H (offer st) 2 (node 220575) 220578 220579 102 747 32 ltac:(lia)
    ltac:(lia) ltac:(vm_compute;reflexivity) A1
    (offer_node d st H 2 220578 209 ltac:(lia) ltac:(vm_compute;reflexivity))) as A2.
  pose proof (select 3 107 150 (tap_expr 8 (low8 220579 102 747))
    ltac:(vm_compute;reflexivity) (small d st H 3 220579 102 747 ltac:(lia) ltac:(vm_compute;auto) A2)) as G3.
  pose proof (sum d st H (offer st) 3 (node 220579) 220582 220584 107 151 32 ltac:(lia)
    ltac:(lia) ltac:(vm_compute;reflexivity) A2
    (offer_node d st H 3 220582 210 ltac:(lia) ltac:(vm_compute;reflexivity))) as A3.
  pose proof (select 4 113 106 (tap_expr 8 (low8 220584 107 151))
    ltac:(vm_compute;reflexivity) (small d st H 4 220584 107 151 ltac:(lia) ltac:(vm_compute;auto) A3)) as G4.
  pose proof (sum d st H (offer st) 4 (node 220584) 220587 220588 113 107 32 ltac:(lia)
    ltac:(lia) ltac:(vm_compute;reflexivity) A3
    (offer_node d st H 4 220587 211 ltac:(lia) ltac:(vm_compute;reflexivity))) as A4.
  pose proof (select 5 117 561 (tap_expr 8 (low8 220588 113 107))
    ltac:(vm_compute;reflexivity) (small d st H 5 220588 113 107 ltac:(lia) ltac:(vm_compute;auto) A4)) as G5.
  pose proof (sum d st H (offer st) 5 (node 220588) 220591 220592 117 562 32 ltac:(lia)
    ltac:(lia) ltac:(vm_compute;reflexivity) A4
    (offer_node d st H 5 220591 212 ltac:(lia) ltac:(vm_compute;reflexivity))) as A5.
  pose proof (select 6 120 260 (tap_expr 8 (low8 220592 117 562))
    ltac:(vm_compute;reflexivity) (small d st H 6 220592 117 562 ltac:(lia) ltac:(vm_compute;auto) A5)) as G6.
  pose proof (sum d st H (offer st) 6 (node 220592) 220596 220597 120 261 32 ltac:(lia)
    ltac:(lia) ltac:(vm_compute;reflexivity) A5
    (offer_node d st H 6 220596 213 ltac:(lia) ltac:(vm_compute;reflexivity))) as A6.
  pose proof (select 7 123 587 (tap_expr 8 (low8 220597 120 261))
    ltac:(vm_compute;reflexivity) (small d st H 7 220597 120 261 ltac:(lia) ltac:(vm_compute;auto) A6)) as G7.
  intro I. do 8 (destruct i; [assumption|]). lia.
Qed.
End Circuit.
End PipelineAdjacentWord.
