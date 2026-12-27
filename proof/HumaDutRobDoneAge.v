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
From Huma Require Import HumaDutRobDoneGrant HumaDutWbBase.
Module RobAge.
Definition tag st f i := word st f *128 + word st i.
Definition left st := tag st 236635 236636.
Definition right st := tag st 236664 236665.
Definition before x y := ((x-y) mod 256 <? 128) && negb ((x-y) mod 256 mod 128 =? 0).
Definition pair f i := join 8 7 (node f) (node i).
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Local Notation G := (good d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma paired f i p q : located 849 p f 1 -> located 849 q i 7 ->
  G 8 (pair f i) (tag st f i).
Proof.
  intros P Q.
  destruct (good_tap d st H 1 (Tap f 1 None 849 p) ltac:(lia) (conj P eq_refl)) as [X A].
  destruct (good_tap d st H 7 (Tap i 7 None 849 q) ltac:(lia) (conj Q eq_refl)) as [Y V].
  pose proof (join_value d st 1 7 _ _ _ _ ltac:(lia) ltac:(lia) A V) as J.
  rewrite (joined 1 7 _ _ ltac:(lia) ltac:(lia) X Y) in J.
  change (0<=word st f<2) in X. change (0<=word st i<128) in Y.
  split;[unfold tag;lia|exact J].
Qed.
Lemma distance k n e g x y :
  row_at cells 8 n = Some (assignment k 8 (VExprBinOp VBinSub e g)) ->
  G 8 e x -> G 8 g y -> word st k=(x-y) mod 256.
Proof.
  intros T [X A] [Y V].
  assert (W:rd d st k = value 8 ((x-y) mod 256)).
  { apply (compute _ _ H _ _ _ _ _ _ T). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
    unfold ev in A,V. rewrite A,V.
    change (value 8 (Z.land (((x mod 2^8 - y mod 2^8) mod 2^8) mod 2^8) (Z.ones 8))
          = value 8 ((x-y) mod 2^8)).
    rewrite Z.land_ones, !Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y) by lia. reflexivity. }
  unfold word. rewrite (WbBase.observed_pin _ _ _ _ _ W). reflexivity.
Qed.
Definition hi k m := Tap k 8 (Some 7) 8 m.
Definition lo k m := Tap k 8 (Some 0) 8 m.
Lemma high k m a n : located 8 m k 8 ->
  row_at cells 32 n = Some (eqn a (VExprUniOp VUniNot (tap_expr 1 (hi k m)))) ->
  B a (word st k <? 128).
Proof.
  intros L T. destruct (good_tap d st H 1 (hi k m) ltac:(lia)
    ltac:(split; [exact L|cbn [hi size offset];lia])) as [X A].
  pose proof (proj1 (good_tap d st H 8 (Tap k 8 None 8 m) ltac:(lia) (conj L eq_refl))) as P.
  change (0<=word st k<256) in P.
  apply (compute _ _ H _ _ _ _ _ _ T). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
  unfold ev in A. rewrite A.
  change (value 1 (Z.land ((Z.b2z (pick st 1 (hi k m) mod 2^1 =? 0) mod 2) mod 2) 1) =
    value 1 (Z.b2z (word st k <? 128))).
  rewrite (Z.mod_small _ _ X).
  assert (V:(pick st 1 (hi k m) =? 0)=(word st k <?128)).
  { change ((bitSlice (word st k) 7 8 =? 0)=(word st k <?128)).
    rewrite bitSlice_alt by lia. unfold bitSlice'.
    change ((word st k/128 mod 2 =? 0)=(word st k <?128)).
    apply Bool.eq_true_iff_eq. rewrite Z.eqb_eq,Z.ltb_lt.
    assert (Y:0<=word st k/128<2).
    { split; [apply Z.div_pos|apply Z.div_lt_upper_bound];lia. }
    rewrite (Z.mod_small _ _ Y). pose proof (Z.div_mod (word st k) 128 ltac:(lia)).
    pose proof (Z.mod_pos_bound (word st k) 128 ltac:(lia)). lia. }
  rewrite V. destruct (_ <? _);reflexivity.
Qed.
Lemma low k m a n : located 8 m k 8 ->
  row_at cells 32 n = Some (eqn a (VExprUniOp VUniOr (tap_expr 7 (lo k m)))) ->
  B a (negb (word st k mod 128 =? 0)).
Proof.
  intros L T. destruct (good_tap d st H 7 (lo k m) ltac:(lia)
    ltac:(split; [exact L|cbn [lo size offset];lia])) as [X A].
  apply (compute _ _ H _ _ _ _ _ _ T). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
  unfold ev in A. rewrite A.
  change (value 1 (Z.land ((Z.b2z (negb (pick st 7 (lo k m) mod 2^7 =? 0)) mod 2) mod 2) 1) =
    value 1 (Z.b2z (negb (word st k mod 128 =? 0)))).
  rewrite (Z.mod_small _ _ X). replace (pick st 7 (lo k m)) with (word st k mod 128).
  - destruct (_ =? _);reflexivity.
  - change (word st k mod 128=bitSlice (word st k) 0 7). rewrite bitSlice_alt by lia.
    unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r. reflexivity.
Qed.
Lemma age_bits :
  B 53525 (before (left st) (right st)) /\
  B 53536 (before (right st) (left st)).
Proof.
  pose proof (paired 236635 236636 663 664 ltac:(vm_compute;auto) ltac:(vm_compute;auto)) as L.
  pose proof (paired 236664 236665 692 693 ltac:(vm_compute;auto) ltac:(vm_compute;auto)) as R.
  pose proof (distance 53522 864 _ _ _ _ ltac:(vm_compute;reflexivity) L R) as X.
  pose proof (distance 53533 865 _ _ _ _ ltac:(vm_compute;reflexivity) R L) as Y.
  unfold before,left,right. rewrite <- X,<- Y.
  split.
  - exact (CsrIrq.land d st H 53525 94 698 53523 53524 _ _ ltac:(vm_compute;reflexivity)
      (high 53522 864 53523 393 ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity))
      (low 53522 864 53524 394 ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity))).
  - exact (CsrIrq.land d st H 53536 94 699 53534 53535 _ _ ltac:(vm_compute;reflexivity)
      (high 53533 865 53534 395 ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity))
      (low 53533 865 53535 396 ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity))).
Qed.
Lemma matching :
  B 53539 (flag st 53537 && (word st 236665 =? word st 236636)).
Proof.
  destruct (good_tap d st H 7 (Tap 236665 7 None 849 693) ltac:(lia)
    ltac:(vm_compute;auto)) as [X A].
  destruct (good_tap d st H 7 (Tap 236636 7 None 849 664) ltac:(lia)
    ltac:(vm_compute;auto)) as [Y V].
  assert (Q:B 53538 (word st 236665 =? word st 236636)).
  { apply (compute d st H 53538 1 8 863 (VExprBinOp VBinEq (node 236665) (node 236636))
      _ ltac:(vm_compute;reflexivity)).
    change (ev d st (node 236665) = value 7 (word st 236665)) in A.
    change (ev d st (node 236636) = value 7 (word st 236636)) in V.
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in A,V. rewrite A,V.
    change (value 1 (Z.land ((Z.b2z (word st 236665 mod 2^7 =? word st 236636 mod 2^7)
      mod 2) mod 2) 1) = value 1 (Z.b2z (word st 236665 =? word st 236636))).
    change (0<=word st 236665<2^7) in X. change (0<=word st 236636<2^7) in Y.
    rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y). destruct (_ =? _);reflexivity. }
  exact (CsrIrq.land d st H 53539 32 397 53537 53538 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit d st H 53537 8 866 ltac:(vm_compute;auto)) Q).
Qed.
End Circuit.
End RobAge.
