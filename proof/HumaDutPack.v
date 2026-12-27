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

From Huma Require Import HumaDutFrame HumaDutStore.
Import Frame NativeStore.
Module Pack.
Definition both n a b := Z.lor (Z.shiftl (a mod 2^n) n) (b mod 2^n).
Lemma upper n a b j : 0 < n -> 0 <= j < n ->
  Z.testbit (both n a b) (j+n) = Z.testbit a j.
Proof.
  intros N J. unfold both. rewrite Z.lor_spec,Z.shiftl_spec by lia.
  rewrite (Z.mod_pow2_bits_high b) by lia. replace (j+n-n) with j by lia.
  now rewrite Z.mod_pow2_bits_low,orb_false_r by lia.
Qed.
Lemma lower n a b j : 0 < n -> 0 <= j < n ->
  Z.testbit (both n a b) j = Z.testbit b j.
Proof.
  intros N J. unfold both. rewrite Z.lor_spec,Z.shiftl_spec_low by lia.
  now rewrite Z.mod_pow2_bits_low by lia.
Qed.
Section Tree.
Variables (d st : State).
Local Notation E := (ev d st).
Lemma evaluate_join n a b x y :
  0 < n < 2^32 -> E a = value n x -> E b = value n y ->
  E (join (2*n) n a b) = value (2*n) (both n x y).
Proof.
  intros N A B. unfold ev, join,RV.cast in *. cbn [evalExpr sfbits]. rewrite A,B.
  change (Sret (HMapBits (szBOr (szBShl (szCastV (Build_SZ (2*n) 32 false)
    (Build_SZ x n false)) (Build_SZ n 32 false)) (Build_SZ y n false))) =
    value (2*n) (both n x y)).
  assert (K : szCastV (Build_SZ (2*n) 32 false) (Build_SZ x n false) =
              Build_SZ (x mod 2^n) (2*n) false).
  { unfold szCastV,szCast'. cbn [szof snof zof].
    rewrite (proj2 (Z.eqb_neq (2*n) n) ltac:(lia)), (proj2 (Z.leb_le n (2*n)) ltac:(lia)).
    reflexivity. }
  rewrite K. unfold szBOr,szBShl,szNorm,szNormZ. cbn [szof snof zof]. rewrite Z.max_l by lia.
  rewrite (Z.mod_small n (2^32) ltac:(lia)).
  assert (P : 0 < 2^n) by (apply Z.pow_pos_nonneg;lia).
  assert (Bnd : forall z, 0 <= z mod 2^n < 2^(2*n)).
  { intro z. destruct (Z.mod_pos_bound z _ P). split; [lia|].
    eapply Z.lt_le_trans; [eassumption|apply Z.pow_le_mono_r;lia]. }
  rewrite !Z.mod_mod by (apply Z.pow_nonzero;lia).
  rewrite (Z.mod_small _ _ (Bnd x)), (Z.mod_small _ _ (Bnd y)).
  assert (T : 0 <= Z.shiftl (x mod 2^n) n < 2^(2*n)).
  { rewrite Z.shiftl_mul_pow2 by lia. replace (2*n) with (n+n) by lia.
    rewrite Z.pow_add_r by lia. pose proof (Z.mod_pos_bound x _ P). nia. }
  now rewrite (Z.mod_small _ _ T).
Qed.
Definition packed w n e (xs : list Z) :=
  0 < w /\ n = Z.of_nat (List.length xs) * w /\
  exists z, E e = value n z /\ forall i v, nth_error xs i = Some v ->
    0 <= v < 2^w /\ forall j, 0 <= j < w ->
     Z.testbit z (j + n - (Z.of_nat i + 1)*w) = Z.testbit v j.
Lemma leaf w e x :
  0 < w -> 0 <= x < 2^w -> E e = value w x -> packed w w e [x].
Proof.
  intros W X V. split; [exact W|]. split; [cbn [List.length];lia|].
  exists x. split; [exact V|]. intros [|[|i]] v A; try discriminate.
  inversion A; subst. split; [assumption|]. intros j J. f_equal. lia.
Qed.
Lemma branch w n e f xs ys :
  0 < n < 2^32 -> packed w n e xs -> packed w n f ys ->
  packed w (2*n) (join (2*n) n e f) (xs++ys).
Proof.
  intros N (W & L & x & A & X) (_ & M & y & B & Y).
  split; [exact W|]. split; [rewrite length_app,Nat2Z.inj_add;nia|].
  exists (both n x y). split; [exact (evaluate_join _ _ _ _ _ N A B)|].
  intros i v T. destruct (lt_dec i (List.length xs)) as [I|I].
  - rewrite nth_error_app1 in T by assumption. destruct (X _ _ T) as [R V].
    split; [assumption|]. intros j J.
    replace (j+2*n-(Z.of_nat i+1)*w) with (j+n-(Z.of_nat i+1)*w+n) by lia.
    rewrite upper by nia. exact (V j J).
  - rewrite nth_error_app2 in T by lia. destruct (Y _ _ T) as [R V].
    assert (K : (i - List.length xs < List.length ys)%nat)
      by (apply nth_error_Some;congruence).
    split; [assumption|]. intros j J.
    specialize (V j J). rewrite Nat2Z.inj_sub in V by lia.
    rewrite lower by nia. rewrite <- V. f_equal. nia.
Qed.
Lemma mask w x : 0 < w -> 0 <= x < 2^w ->
  szBAnd (Build_SZ x w false) (Build_SZ (2^w-1) w false) = Build_SZ x w false.
Proof.
  intros W X. unfold szBAnd,szNorm,szNormZ. cbn [zof szof snof].
  rewrite Z.max_id, !Z.mod_mod by (apply Z.pow_nonzero;lia).
  rewrite (Z.mod_small _ _ X), (Z.mod_small (2^w-1) (2^w) ltac:(lia)).
  replace (2^w-1) with (Z.ones w) by (rewrite Z.ones_equiv; lia). rewrite Z.land_ones by lia. now rewrite (Z.mod_small _ _ X).
Qed.
Lemma resize_same w e x : 0 < w -> 0 <= x < 2^w ->
  E e = value w x -> E (RV.resize w e) = value w x.
Proof.
  intros W X A. unfold ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits].
  rewrite A.
  change (Sret (HMapBits (szBAnd (szCastV (Build_SZ w 32 false) (Build_SZ x w false))
     (Build_SZ (2^w-1) w false))) = value w x).
  unfold szCastV. cbn [zof szof]. rewrite Z.eqb_refl,(mask _ _ W X). reflexivity.
Qed.
Definition shr w e := VExprBinOp VBinShr e
  (VExprBinOp VBinMul (low 106609 3) (RV.num w)).
Lemma trunc w z : 0 < w ->
  szCastV (Build_SZ w 32 false) (Build_SZ z (8*w) false) = Build_SZ (z mod 2^w) w false.
Proof.
  intro W. unfold szCastV,szCast'. cbn [szof snof zof].
  rewrite (proj2 (Z.eqb_neq w (8*w)) ltac:(lia)),(proj2 (Z.leb_gt (8*w) w) ltac:(lia)).
  reflexivity.
Qed.
Lemma shift w e i z :
  0 < w <= 32 -> 0 <= i < 8 ->
  E (low 106609 3) = value 3 (7-i) -> E e = value (8*w) z ->
  E (RV.resize w (shr w e)) =
    value w ((Z.shiftr (z mod 2^(8*w)) ((7-i)*w)) mod 2^w).
Proof.
  intros W I A B. unfold ev,RV.resize,RV.cast,shr in *. cbn [evalExpr sfbits].
  rewrite A,B.
  change (Sret (HMapBits (szBAnd
     (szCastV (Build_SZ w 32 false)
        (Build_SZ (Z.shiftr (z mod 2^(8*w)) ((((7-i) mod 2^3) * (w mod 2^32)) mod 2^32)) (8*w) false))
     (Build_SZ (2^w-1) w false))) = value w ((Z.shiftr (z mod 2^(8*w)) ((7-i)*w)) mod 2^w)).
  rewrite (Z.mod_small (7-i) (2^3) ltac:(lia)),(Z.mod_small w (2^32) ltac:(lia)),
    (Z.mod_small ((7-i)*w) (2^32) ltac:(nia)),trunc by lia.
  rewrite mask by (try lia;apply Z.mod_pos_bound;apply Z.pow_pos_nonneg;lia). reflexivity.
Qed.
Lemma select w e xs i v :
  0 < w <= 32 -> (i < 8)%nat ->
  E (low 106609 3) = value 3 (7-Z.of_nat i) ->
  packed w (8*w) e xs -> nth_error xs i = Some v ->
  E (RV.resize w (shr w e)) = value w v.
Proof.
  intros W I A (_ & _ & z & B & P) T. destruct (P _ _ T) as [V G].
  rewrite (shift w e (Z.of_nat i) z W ltac:(lia) A B).
  f_equal. apply Z.bits_inj. intro j. destruct (Z_lt_ge_dec j w) as [L|L].
  - rewrite Z.mod_pow2_bits_low by lia.
    destruct (Z_lt_ge_dec j 0) as [J|J].
    + now rewrite !Z.testbit_neg_r by lia.
    + rewrite Z.shiftr_spec, Z.mod_pow2_bits_low by nia.
      rewrite <- (G j ltac:(lia)). f_equal. nia.
  - rewrite Z.mod_pow2_bits_high by lia. rewrite <- (Z.mod_small _ _ V) at 1.
    now rewrite Z.mod_pow2_bits_high by lia.
Qed.
End Tree.
End Pack.
