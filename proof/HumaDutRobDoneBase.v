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
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutEdge.
Module Done.
Definition count st := word st 256600.
Definition pending st i := pick st 3 (RobFlags.row i 16).
Definition ready st i := Z.of_nat i < count st /\ pending st i = 0.

Lemma joined w n x y :
  0<w -> 0<n -> 0<=x<2^w -> 0<=y<2^n ->
  parts x y w n = x * 2^n + y.
Proof.
  intros W N X Y. unfold parts.
  assert (L : Z.land (Z.shiftl (x mod 2^w) n) (y mod 2^n) = 0).
  { apply Z.bits_inj. intro j. rewrite Z.land_spec, Z.bits_0.
    destruct (Z_lt_ge_dec j n).
    - now rewrite Z.shiftl_spec_low by lia.
    - rewrite Z.mod_pow2_bits_high by lia. now rewrite andb_false_r. }
  rewrite <- Z.lxor_lor, <- Z.add_nocarry_lxor by exact L.
  rewrite (Z.mod_small _ _ X), (Z.mod_small _ _ Y). now rewrite Z.shiftl_mul_pow2 by lia.
Qed.
Section Frame.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation E := (ev d st).
Local Notation B := (PhysicalGuard.read d st).

Lemma pending_test k p n i :
  (i < 8)%nat ->
  row_at cells p n = Some (eqn k (VExprUniOp VUniNot (tap_expr 3 (RobFlags.row i 16)))) ->
  B k (pending st i =? 0).
Proof.
  intros I R. apply (compute _ _ H _ _ _ _ _ _ R).
  assert (P : proper 3 (RobFlags.row i 16)).
  { split; [do 8 (destruct i;[vm_compute;auto|]);lia|cbn;lia]. }
  destruct (good_tap _ _ H 3 _ ltac:(lia) P) as [W A].
  unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in A. rewrite A.
  change (value 1 (Z.land ((Z.b2z ((pending st i mod 2^3) =? 0) mod 2) mod 2) 1) = value 1 (Z.b2z (pending st i =? 0))).
  change (0<=pending st i<2^3) in W. rewrite (Z.mod_small _ _ W). destruct (pending st i =? 0); reflexivity.
Qed.
Lemma count_value : good d st 8 (node 256600) (count st).
Proof.
  exact (good_tap _ _ H 8 (Tap 256600 8 None 863 518) ltac:(lia) ltac:(vm_compute;auto)).
Qed.
Lemma in_window k n i :
  (i < 8)%nat ->
  row_at cells 8 n = Some (eqn k (VExprBinOp VBinGt (node 256600) (RV.lit 8 (Z.of_nat i)))) ->
  B k (Z.gtb (count st) (Z.of_nat i)).
Proof.
  intros I R. apply (compute _ _ H _ _ _ _ _ _ R).
  destruct count_value as [V A]. unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in A. rewrite A.
  change (value 1 (Z.land ((Z.b2z (Z.gtb (count st mod 2^8) (Z.of_nat i mod 2^8)) mod 2) mod 2) 1) =
          value 1 (Z.b2z (Z.gtb (count st) (Z.of_nat i)))).
  rewrite (Z.mod_small _ _ V), (Z.mod_small (Z.of_nat i) (2^8) ltac:(lia)).
  destruct (Z.gtb _ _); reflexivity.
Qed.

Definition implies_one k (P : Prop) := exists b, B k b /\ (b = true -> P).
Lemma base i k a b p n m q r :
  (i<8)%nat ->
  row_at cells 8 m = Some (eqn a (VExprBinOp VBinGt (node 256600) (RV.lit 8 (Z.of_nat i)))) ->
  row_at cells q r = Some (eqn b (VExprUniOp VUniNot (tap_expr 3 (RobFlags.row i 16)))) ->
  row_at cells p n = Some (eqn k (VExprBinOp VBinLAnd (node a) (node b))) ->
  implies_one k (ready st i).
Proof.
  intros I R T C. eexists. split.
  - exact (CsrIrq.land d st H _ _ _ _ _ _ _ C (in_window _ _ _ I R) (pending_test _ _ _ _ I T)).
  - rewrite andb_true_iff, Z.gtb_lt, Z.eqb_eq. auto.
Qed.
Lemma gate k p n a b q r P :
  implies_one a P -> located q r b 1 ->
  row_at cells p n = Some (eqn k (VExprBinOp VBinLAnd (node a) (node b))) ->
  implies_one k P.
Proof.
  intros [x [A J]] T R. eexists. split.
  - exact (CsrIrq.land d st H _ _ _ _ _ _ _ R A (tap_bit d st H _ _ _ T)).
  - intro G. exact (J (proj1 (proj1 (andb_true_iff _ _) G))).
Qed.
Lemma veto k p n a b q r P :
  implies_one a P -> located q r b 1 ->
  row_at cells p n = Some (eqn k (VExprCond (node b) (RV.lit 1 0) (node a))) ->
  implies_one k P.
Proof.
  intros [x [A J]] T R. eexists. split.
  - exact (gate_drop d st H _ _ _ _ _ _ _ R (tap_bit d st H _ _ _ T) A).
  - intro G. exact (J (proj2 (proj1 (andb_true_iff _ _) G))).
Qed.

Definition implies_full w e (P:Prop) :=
  exists v, good d st w e v /\ (v = 2^w-1 -> P).
Lemma leaf k P : implies_one k P -> implies_full 1 (node k) P.
Proof.
  intros [b [B0 I]]. exists (Z.b2z b). split.
  - split; [destruct b;cbn;lia|exact B0].
  - destruct b; [auto|discriminate].
Qed.
Lemma pad w : 0<w -> implies_full w (RV.lit w (2^w-1)) True.
Proof.
  intro W. exists (2^w-1). pose proof (Z.pow_pos_nonneg 2 w ltac:(lia) ltac:(lia)).
  split;[split;[lia|reflexivity]|auto].
Qed.
Lemma combine w n a b P Q :
  0<w -> 0<n<2^32 ->
  implies_full w a P -> implies_full n b Q ->
  implies_full (w+n) (join (w+n) n a b) (P /\ Q).
Proof.
  intros W N [x [[X E1] A]] [y [[Y E2] B0]].
  exists (parts x y w n). pose proof (join_value d st _ _ _ _ _ _ W N E1 E2) as E0.
  assert (R : parts x y w n = x*2^n+y) by (apply joined;lia).
  split; [split;[rewrite R,Z.pow_add_r by lia;nia|exact E0]|].
  rewrite R,Z.pow_add_r by lia. intro E3. split;[apply A|apply B0];nia.
Qed.
Lemma reduce p n k e P :
  implies_full 8 e P ->
  row_at cells p n = Some (eqn k (VExprUniOp VUniAnd e)) ->
  implies_one k P.
Proof.
  intros [x [[X A] J]] R. exists (szNormS (Build_SZ x 8 false) =? -1). split.
  - apply (compute _ _ H _ _ _ _ _ _ R). unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits].
    unfold ev in A. rewrite A.
    change (value 1 (Z.land ((Z.b2z (szNormS (Build_SZ x 8 false) =? -1) mod 2) mod 2) 1) =
      value 1 (Z.b2z (szNormS (Build_SZ x 8 false) =? -1))).
    destruct (_ =? -1);reflexivity.
  - intro Q. apply J. apply Z.eqb_eq in Q.
    change ((x mod 2^8 + 128) mod 256 - 128 = -1) in Q.
    rewrite (Z.mod_small _ _ X) in Q. change (0<=x<256) in X.
    pose proof (Z.div_mod (x+128) 256 ltac:(lia)). lia.
Qed.
End Frame.
End Done.
