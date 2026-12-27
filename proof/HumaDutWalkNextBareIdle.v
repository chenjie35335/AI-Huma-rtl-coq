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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutLoadFetch HumaDutEdgeRetire.
From Huma Require Import HumaDutLoadCore HumaDutFetchLine HumaDutRobFlags HumaDutMemoryValid
  HumaDutCsrIrq HumaDutWalkBank2 HumaDutPriority HumaDutPc.
From Huma Require Import HumaDutFetchValid HumaDutWalkBank0 HumaDutWalkBank1.
From Huma Require Import HumaDutReadRoute HumaDutReadTree HumaDutArbBus.
Import LoadLogic.
From Huma Require Import HumaDutWalkNextBare.
Module WalkIdle.
Definition hit st := flag st 159120 = true /\ flag st 158920 = true.
Definition req st := if flag st 261672 then word st 261671 else word st 160228.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma inv k p n a x :
  row_at cells p n = Some (eqn k (VExprUniOp VUniNot (node a))) ->
  B a x -> B k (negb x).
Proof.
  intros R X. apply (compute _ _ H _ _ _ _ _ _ R).
  unfold ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold PhysicalGuard.read in X.
  rewrite X. destruct x;reflexivity.
Qed.
Hypothesis I:hit st.
Lemma idle : B 158920 true.
Proof. rewrite <- (proj2 I). exact (tap_bit _ _ H 158920 14 166 ltac:(vm_compute;auto)). Qed.
Lemma ready : B 159120 true.
Proof. rewrite <- (proj1 I). exact (tap_bit _ _ H 159120 482 383 ltac:(vm_compute;auto)). Qed.
Lemma control : flag st 160114 = true /\ B 158854 (negb (flag st 261672)).
Proof.
  pose proof (tap_bit _ _ H 261672 866 1109 ltac:(vm_compute;auto)) as R.
  pose proof (inv 158869 14 134 261672 _ ltac:(vm_compute;reflexivity) R) as X.
  pose proof (CsrIrq.land _ _ H 158853 357 415 158869 160230 _ _ ltac:(vm_compute;reflexivity) X
    (tap_bit _ _ H 160230 356 419 ltac:(vm_compute;auto))) as A.
  pose proof (CsrIrq.land _ _ H 160120 455 305 160114 160119 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 160114 360 168 ltac:(vm_compute;auto))
    (tap_bit _ _ H 160119 453 18 ltac:(vm_compute;auto))) as P.
  pose proof (CsrIrq.land _ _ H 158854 457 161 158853 160120 _ _ ltac:(vm_compute;reflexivity) A P) as U.
  pose proof (CsrIrq.land _ _ H 158855 457 162 261672 160120 _ _ ltac:(vm_compute;reflexivity) R P) as V.
  pose proof (CsrIrq.lor _ _ H 158856 461 3 158854 158855 _ _ ltac:(vm_compute;reflexivity) U V) as W.
  pose proof (CsrIrq.land _ _ H 158857 475 601 158856 158870 _ _ ltac:(vm_compute;reflexivity) W
    (tap_bit _ _ H 158870 473 633 ltac:(vm_compute;auto))) as L.
  pose proof (ReadTree.select_bit _ _ H 159119 480 8 158920 (node 158857) (node 158887)
    true _ _ ltac:(vm_compute;reflexivity) idle (ReadTree.good_bit _ _ _ _ L)
    (ReadTree.good_bit _ _ _ _ (tap_bit _ _ H 158887 162 394 ltac:(vm_compute;auto)))) as Q.
  pose proof (CsrIrq.land _ _ H 159120 482 383 177162 159119 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 177162 96 134 ltac:(vm_compute;auto)) Q) as Y.
  pose proof (ReadRoute.bit_value _ _ _ _ Y) as E. rewrite (proj1 I) in E.
  symmetry in E. apply andb_true_iff in E as [_ E]. apply andb_true_iff in E as [E _].
  clear - E U.
  destruct (flag st 261672), (flag st 160114), (flag st 160119), (flag st 160230);
    try discriminate; (split; [reflexivity|exact U]).
Qed.
Lemma pc : word st 160128 = req st.
Proof.
  pose proof (PhysicalPc.get d st H 261671 32 866 1108 ltac:(vm_compute;auto)) as P.
  pose proof (PhysicalPc.get d st H 160228 32 105 686 ltac:(vm_compute;auto)) as Q.
  pose proof (mux d st H 158865 461 2 32 158854 (node 160228) (node 261671)
    _ (word st 160228) (word st 261671) ltac:(vm_compute;reflexivity) ltac:(lia) (proj2 control) Q P) as A.
  pose proof (mux d st H 159121 464 812 32 158920 (node 158865) (node 261671)
    true _ (word st 261671) ltac:(vm_compute;reflexivity) ltac:(lia) idle A P) as B0.
  assert (Z0 : good d st 32 (RV.lit 32 0) 0) by (split;[cbn;lia|reflexivity]).
  pose proof (mux d st H 160128 483 720 32 159120 (node 159121) (RV.lit 32 0)
    true _ _ ltac:(vm_compute;reflexivity) ltac:(lia) ready B0 Z0) as C.
  rewrite (WalkBare.measured _ _ H 160128 32 483 720 _ ltac:(vm_compute;auto) C).
  unfold req. destruct (flag st 261672);reflexivity.
Qed.
Lemma tag : word st 158937 = bitSlice (word st 160128) 12 32.
Proof.
  pose proof (tap_bit _ _ H 261672 866 1109 ltac:(vm_compute;auto)) as R.
  pose proof (good_tap d st H 20 (Tap 261671 32 (Some 12) 866 1108) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate)) as P.
  pose proof (good_tap d st H 20 (Tap 160228 32 (Some 12) 105 686) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate)) as Q.
  pose proof (mux d st H 158937 110 171 20 261672
    (tap_expr 20 (Tap 261671 32 (Some 12) 866 1108)) (tap_expr 20 (Tap 160228 32 (Some 12) 105 686))
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) R P Q) as A.
  rewrite (WalkBare.measured _ _ H 158937 20 110 171 _ ltac:(vm_compute;auto) A),pc.
  unfold req. destruct (flag st 261672);reflexivity.
Qed.
Theorem fill : WalkBare.bypass st ->
  word st 177165 = bitSlice (word st 160128) 12 32 /\ flag st 159122 = false.
Proof.
  intro M. destruct (WalkBare.response d st H (proj1 control) M) as (P & F & _).
  pose proof (PhysicalPc.get d st H 160125 20 461 8 ltac:(vm_compute;auto)) as X.
  pose proof (PhysicalPc.get d st H 261664 20 866 1101 ltac:(vm_compute;auto)) as Y.
  pose proof (mux d st H 177165 464 823 20 158920 (node 160125) (node 261664)
    true (word st 160125) (word st 261664) ltac:(vm_compute;reflexivity) ltac:(lia) idle X Y) as Z0.
  split.
  - rewrite (WalkBare.measured _ _ H 177165 20 464 823 _ ltac:(vm_compute;auto) Z0),P. exact tag.
  - pose proof (CsrIrq.land _ _ H 158866 480 5 158857 160122 _ _ ltac:(vm_compute;reflexivity)
      (tap_bit _ _ H 158857 475 601 ltac:(vm_compute;auto))
      (tap_bit _ _ H 160122 453 19 ltac:(vm_compute;auto))) as T.
    rewrite F,andb_false_r in T.
    exact (ReadRoute.bit_value d st _ _ (CsrIrq.land _ _ H 159122 482 381 158920 158866 _ _
      ltac:(vm_compute;reflexivity) idle T)).
Qed.
End Run.
End WalkIdle.
