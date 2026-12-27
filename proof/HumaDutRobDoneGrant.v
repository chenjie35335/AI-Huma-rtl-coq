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
From Huma Require Import HumaDutWbBase.
Module RobGrant.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma logical_not k p n a x :
  row_at cells p n = Some (eqn k (VExprUniOp VUniNot (node a))) ->
  B a x -> B k (negb x).
Proof.
  intros T X. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
  unfold PhysicalGuard.read in X. rewrite X. destruct x;reflexivity.
Qed.
Lemma nonempty : B 57662 (negb (count st =? 0)).
Proof.
  destruct (count_value d st H) as [R V].
  apply (compute _ _ H 57662 1 8 977 (VExprUniOp VUniOr (node 256600)) _
    ltac:(vm_compute;reflexivity)).
  unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in V. rewrite V.
  change (value 1 (Z.land ((Z.b2z (negb ((count st mod 2^8) =? 0)) mod 2) mod 2) 1) =
      value 1 (Z.b2z (negb (count st =? 0)))).
  rewrite (Z.mod_small _ _ R). destruct (count st =? 0);reflexivity.
Qed.
Lemma window : flag st 58457 = true -> flag st 236994 = false /\ 0 < count st.
Proof.
  pose proof (logical_not 58455 3 663 236994 _ ltac:(vm_compute;reflexivity)
    (tap_bit d st H 236994 849 1022 ltac:(vm_compute;auto))) as M.
  pose proof (CsrIrq.land d st H 58457 32 477 58455 57662 _ _ ltac:(vm_compute;reflexivity) M nonempty) as E.
  rewrite (ReadRoute.bit_value _ _ _ _ E),andb_true_iff,!negb_true_iff,Z.eqb_neq.
  pose proof (proj1 (count_value d st H)). intuition lia.
Qed.
Lemma single_mask : word st 58583 =
  if CsrIrq.taken st || flag st 58453 then 1 else word st 58582.
Proof.
  pose proof (CsrIrq.lor d st H 58454 286 41 58447 58453 _ _ ltac:(vm_compute;reflexivity)
    (proj1 (CsrIrq.actual d st H)) (tap_bit _ _ H 58453 279 522 ltac:(vm_compute;auto))) as S.
  pose proof (good_tap _ _ H 8 (Tap 58582 8 None 295 230)
    ltac:(lia) ltac:(vm_compute;auto)) as G.
  pose proof (proj2 (mux _ _ H 58583 296 549 8 58454 (RV.lit 8 1) (node 58582) _ 1 (word st 58582)
    ltac:(vm_compute;reflexivity) ltac:(lia) S ltac:(split;[lia|reflexivity]) G)) as U.
  unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ U). reflexivity.
Qed.
Lemma head : flag st 58453 = true ->
  pending st 0 = 0 /\ flag st 58446 = true /\
  (flag st 58214 = true -> flag st 158364 = false).
Proof.
  pose proof (CsrIrq.land d st H 58449 277 91 58459 58446 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit d st H 58459 121 366 ltac:(vm_compute;auto))
    (tap_bit d st H 58446 270 420 ltac:(vm_compute;auto))) as A.
  pose proof (CsrIrq.land d st H 58450 278 655 58449 58191 _ _ ltac:(vm_compute;reflexivity) A
    (pending_test d st H 58191 218 274 0 ltac:(lia) ltac:(vm_compute;reflexivity))) as Q.
  pose proof (CsrIrq.land d st H 58451 250 229 58214 158364 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit d st H 58214 247 151 ltac:(vm_compute;auto))
    (tap_bit d st H 158364 13 435 ltac:(vm_compute;auto))) as F.
  pose proof (logical_not 58452 251 77 58451 _ ltac:(vm_compute;reflexivity) F) as N.
  pose proof (CsrIrq.land d st H 58453 279 522 58450 58452 _ _ ltac:(vm_compute;reflexivity) Q N) as T.
  rewrite (ReadRoute.bit_value _ _ _ _ T),!andb_true_iff,negb_true_iff,Z.eqb_eq,andb_false_iff.
  intros [[[_ S] P] V]. split; [exact P|]. split; [exact S|]. intuition congruence.
Qed.
End Circuit.
End RobGrant.
