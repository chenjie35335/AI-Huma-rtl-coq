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
From Huma Require Import HumaDutRobDoneAge HumaDutRobDoneGrant.
Module RobWinner.
Import RobAge.
Definition a st := flag st 53518.
Definition b st := flag st 53529.
Definition wa st := a st && negb (b st && before (RobAge.left st) (RobAge.right st)).
Definition wb st := b st && negb (a st && (before (RobAge.right st) (RobAge.left st) ||
  (flag st 53537 && (word st 236665 =? word st 236636)))).
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma zeroX k p n e x :
  row_at cells p n = Some (eqn k (VExprUniOp VUniNot (join 2 1 (node e) (RV.lit 1 0)))) ->
  B e x -> B k (negb x).
Proof.
  intros T X. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,node,join,RV.resize,RV.cast. cbn [evalExpr sfbits].
  unfold PhysicalGuard.read in X. rewrite X. destruct x;reflexivity.
Qed.
Lemma zeroY k p n e x :
  row_at cells p n = Some (eqn k (VExprUniOp VUniNot (join 2 1 (RV.lit 1 0) (node e)))) ->
  B e x -> B k (negb x).
Proof.
  intros T X. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,node,join,RV.resize,RV.cast. cbn [evalExpr sfbits].
  unfold PhysicalGuard.read in X. rewrite X. destruct x;reflexivity.
Qed.
Lemma selectors : B 53528 (wa st) /\ B 53545 (wb st) /\ B 53553 (b st || a st).
Proof.
  pose proof (tap_bit _ _ H 53518 297 811 ltac:(vm_compute;auto)) as A.
  pose proof (tap_bit _ _ H 53529 297 817 ltac:(vm_compute;auto)) as C.
  destruct (age_bits _ _ H) as [X Y].
  pose proof (CsrIrq.land _ _ H 53526 302 500 53529 53525 _ _ ltac:(vm_compute;reflexivity) C X) as W.
  pose proof (CsrIrq.lor _ _ H 53540 104 608 53536 53539 _ _ ltac:(vm_compute;reflexivity)
    Y (matching _ _ H)) as U.
  pose proof (CsrIrq.land _ _ H 53541 302 489 53518 53540 _ _ ltac:(vm_compute;reflexivity) A U) as Z.
  split.
  - exact (CsrIrq.land _ _ H 53528 309 5 53518 53527 _ _ ltac:(vm_compute;reflexivity)
      A (zeroX 53527 306 216 53526 _ ltac:(vm_compute;reflexivity) W)).
  - split.
    + exact (CsrIrq.land _ _ H 53545 309 2 53529 53542 _ _ ltac:(vm_compute;reflexivity)
        C (zeroY 53542 306 206 53541 _ ltac:(vm_compute;reflexivity) Z)).
    + apply (compute d st H 53553 1 302 501 (VExprUniOp VUniOr (join 2 1 (node 53529) (node 53518)))
        _ ltac:(vm_compute;reflexivity)).
      unfold ev,node,join,RV.resize,RV.cast. cbn [evalExpr sfbits].
      unfold a,b. unfold PhysicalGuard.read in A,C. rewrite C,A.
      destruct (flag st 53529),(flag st 53518);reflexivity.
Qed.
Lemma competing : word st 236636 <> word st 236665 ->
  before (RobAge.left st) (RobAge.right st) = negb (before (RobAge.right st) (RobAge.left st)).
Proof.
  intro N. pose proof (proj1 (good_tap d st H 7 (Tap 236665 7 None 849 693) ltac:(lia)
    ltac:(vm_compute;auto))) as X.
  pose proof (proj1 (good_tap d st H 7 (Tap 236636 7 None 849 664) ltac:(lia)
    ltac:(vm_compute;auto))) as Y.
  change (0<=word st 236665<128) in X. change (0<=word st 236636<128) in Y.
  unfold before. set (u:=RobAge.left st-RobAge.right st).
  replace (RobAge.right st-RobAge.left st) with (-u) by (unfold u;lia).
  assert (NZ:u mod 256 mod 128 <> 0).
  { rewrite <- Znumtheory.Zmod_div_mod by (try lia;exists 2;reflexivity).
    pose proof (Z.div_mod u 128 ltac:(lia)). unfold u,RobAge.left,RobAge.right,tag in *. lia. }
  assert (T:0<u mod 256<256).
  { pose proof (Z.mod_pos_bound u 256 ltac:(lia)).
    destruct (Z.eq_dec (u mod 256) 0) as [E|E];[rewrite E in NZ;contradiction|lia]. }
  assert (V:(-u) mod 256=256-u mod 256).
  { rewrite <- (Z.mod_opp_l_nz u 256) by lia. reflexivity. }
  assert (C:(-u) mod 256 mod 128<>0).
  { rewrite V. pose proof (Z.div_mod (256-u mod 256) 128 ltac:(lia)).
    pose proof (Z.div_mod (u mod 256) 128 ltac:(lia)).
    pose proof (Z.mod_pos_bound (u mod 256) 128 ltac:(lia)). lia. }
  assert (M:u mod 256<>128) by (intro E;rewrite E in NZ;contradiction).
  rewrite (proj2 (Z.eqb_neq _ _) NZ),(proj2 (Z.eqb_neq _ _) C),V,!andb_true_r.
  apply Bool.eq_true_iff_eq. rewrite negb_true_iff,Z.ltb_ge,Z.ltb_lt. lia.
Qed.
Lemma same : word st 236636 = word st 236665 ->
  before (RobAge.left st) (RobAge.right st)=false.
Proof.
  intro E. unfold before. rewrite <- Znumtheory.Zmod_div_mod by (try lia;exists 2;reflexivity).
  unfold RobAge.left,RobAge.right,tag. rewrite E.
  replace (word st 236635 * 128 + word st 236665 - (word st 236664 *128 + word st 236665))
    with ((word st 236635-word st 236664)*128) by ring.
  rewrite Z.mod_mul by lia. now rewrite andb_false_r.
Qed.
Lemma arbitration : (b st || a st)=true ->
  ((wa st || wb st)=true /\ (wa st=true -> wb st=true -> word st 236636=word st 236665)).
Proof.
  intro F. unfold wa,wb.
  destruct (Z.eq_dec (word st 236636) (word st 236665)) as [E|E].
  - rewrite (same E). destruct (b st),(a st);cbn in *;intuition congruence.
  - rewrite (competing E), (proj2 (Z.eqb_neq _ _) (not_eq_sym E)).
    destruct (b st),(a st),(before _ _),(flag st 53537);cbn in *;intuition congruence.
Qed.
End Circuit.
End RobWinner.
