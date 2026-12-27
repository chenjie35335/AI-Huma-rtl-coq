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
Module RobDispatch.
Import RobTally RobFree.
Definition destination := [220567;220571;220576;220580;220585;220589;220593;220598].
Definition index st i := word st (nth i destination 0) mod 128.
Definition tail st := (RobCursor.head st + Done.count st) mod 128.
Definition cat7 e := join 8 7 (RV.lit 1 0) e.
Definition pointer := tap_expr 7 (Tap 58661 8 (Some 0) 10 1076).
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Local Notation G := (good d st).
Lemma plus a b x y k p n :
  row_at cells p n = Some (assignment k 8 (VExprBinOp VBinAdd a b)) ->
  G 8 a x -> G 8 b y -> G 8 (node k) ((x+y) mod 256).
Proof.
  intros T [X A] [Y V]. split;[apply Z.mod_pos_bound;lia|].
  apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in A,V. rewrite A,V.
  change (value 8 (Z.land (((x mod 2^8 + y mod 2^8) mod 2^8) mod 2^8) (Z.ones 8))
          = value 8 ((x+y) mod 2^8)).
  rewrite Z.land_ones, !Z.mod_mod, (Z.mod_small _ _ X),(Z.mod_small _ _ Y) by lia. reflexivity.
Qed.
Lemma widen e x : G 7 e x -> G 8 (cat7 e) x.
Proof.
  intros [X A]. split; [lia|].
  pose proof (join_value d st 1 7 (RV.lit 1 0) _ 0 _ ltac:(lia) ltac:(lia) eq_refl A) as J.
  rewrite (joined 1 7 0 _ ltac:(lia) ltac:(lia) ltac:(lia) X),Z.mul_0_l,Z.add_0_l in J. exact J.
Qed.
Lemma tail_ok : G 8 (cat7 pointer) (tail st).
Proof.
  pose proof (plus (cat7 (node 260315)) (node 256600) _ _ 58661 10 1076
    ltac:(vm_compute;reflexivity) (widen _ _ (good_tap d st H 7 (Tap 260315 7 None 865 1256)
      ltac:(lia) ltac:(vm_compute;auto))) (Done.count_value _ _ H)) as V.
  pose proof (good_tap d st H 7 (Tap 58661 8 (Some 0) 10 1076) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate)) as X.
  change (G 7 pointer (bitSlice (word st 58661) 0 7)) in X.
  assert (E:bitSlice (word st 58661) 0 7 = tail st).
  { unfold word. rewrite (WbBase.observed_pin d st 58661 8 _ (proj2 V)).
    change (bitSlice ((RobCursor.head st + Done.count st) mod 256) 0 7 = tail st).
    rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r.
    symmetry. apply Znumtheory.Zmod_div_mod; [lia|lia|exists 2;reflexivity]. }
  rewrite E in X. exact (widen _ _ X).
Qed.
Lemma select i p n e :
  row_at cells p n = Some (assignment (nth i destination 0) 8 (VExprBinOp VBinAdd (cat7 pointer) e)) ->
  G 8 e (tally (offer st) i) ->
  index st i = (RobCursor.head st + (Done.count st + tally (offer st) i)) mod 128.
Proof.
  intros T X. destruct (plus _ _ _ _ _ _ _ T tail_ok X) as [_ V].
  unfold index,word. rewrite (WbBase.observed_pin d st _ _ _ V).
  change (((tail st+tally (offer st) i) mod 256) mod 128 =
    (RobCursor.head st + (Done.count st + tally (offer st) i)) mod 128).
  rewrite <- Znumtheory.Zmod_div_mod by (try lia;exists 2;reflexivity).
  unfold tail. rewrite Z.add_assoc. apply Z.add_mod_idemp_l;lia.
Qed.
Theorem actual i : (i<8)%nat ->
  index st i = (RobCursor.head st + (Done.count st + tally (offer st) i)) mod 128.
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
End RobDispatch.
