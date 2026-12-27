From coqutil.Z Require Import BitOps.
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

From Huma Require Import HumaDutFrame HumaStore LatestVisibleWrite.
From Huma Require HumaStoreChecker.
Import Frame.
Module NativeStore.
Definition join m n a b := VExprBinOp VBinBOr (VExprBinOp VBinShl (RV.cast m a) (RV.num n)) b.
Definition cmp w := test (RV.lit 6 w) (low 100016 6).
Definition cmp64 := test (RV.lit 7 64) (join 7 6 (RV.lit 1 0) (low 100016 6)).
Definition choose k m b := VExprCond (node k) (RV.lit 64 m) b.
Definition sizes w := w = 8 \/ w = 16 \/ w = 32.

Definition value w x := (Sret (bits w x) : trsOk State).
Section Compare.
Variables (d st : State).
Hypothesis H : observed d st.
Local Notation R := (rd d st).
Local Notation E := (ev d st).
Lemma masks w :
  E (low 100016 6) = value 6 w -> sizes w ->
  R 207853 = value 64 (spec_mask w).
Proof.
  intros Q L.
  assert (A : R 207806 = value 1 (Z.b2z (8 =? w))).
  { apply (compute _ _ H 207806 1 286 79 (cmp 8) _ ltac:(vm_compute;reflexivity)).
    unfold cmp,test,RV.resize,RV.cast,ev. cbn [evalExpr sfbits].
    unfold ev in Q. rewrite Q. destruct L as [-> | [-> | ->]];reflexivity. }
  assert (B : R 207824 = value 1 (Z.b2z (16 =? w))).
  { apply (compute _ _ H 207824 1 286 80 (cmp 16) _ ltac:(vm_compute;reflexivity)).
    unfold cmp,test,RV.resize,RV.cast,ev. cbn [evalExpr sfbits].
    unfold ev in Q. rewrite Q. destruct L as [-> | [-> | ->]];reflexivity. }
  assert (C : R 207832 = value 1 (Z.b2z (32 =? w))).
  { apply (compute _ _ H 207832 1 286 81 (cmp 32) _ ltac:(vm_compute;reflexivity)).
    unfold cmp,test,RV.resize,RV.cast,ev. cbn [evalExpr sfbits].
    unfold ev in Q. rewrite Q. destruct L as [-> | [-> | ->]];reflexivity. }
  assert (D : R 207848 = value 1 0).
  { apply (compute _ _ H 207848 1 286 82 cmp64 _ ltac:(vm_compute;reflexivity)).
    unfold cmp64,test,join,RV.resize,RV.cast,ev. cbn [evalExpr sfbits].
    unfold ev in Q. rewrite Q. destruct L as [-> | [-> | ->]];reflexivity. }
  unfold rd in A,B,C,D.
  assert (X : R 207813 = value 64 (if 8 =? w then 255 else 0)).
  { apply (compute _ _ H 207813 64 287 143 (choose 207806 255 (RV.lit 64 0)) _ ltac:(vm_compute;reflexivity)).
    unfold choose,node,RV.resize,RV.cast,ev. cbn [evalExpr]. rewrite A.
    destruct L as [-> | [-> | ->]]; reflexivity. }
  assert (Y : R 207825 = value 64 (if 16 =? w then 65535 else if 8 =? w then 255 else 0)).
  { apply (compute _ _ H 207825 64 288 243 (choose 207824 65535 (node 207813)) _ ltac:(vm_compute;reflexivity)).
    unfold choose,node,RV.resize,RV.cast,ev. cbn [evalExpr]. unfold rd in X. rewrite B,X.
    destruct L as [-> | [-> | ->]]; reflexivity. }
  assert (Z0 : R 207843 = value 64 (spec_mask w)).
  { apply (compute _ _ H 207843 64 295 249 (choose 207832 4294967295 (node 207825)) _ ltac:(vm_compute;reflexivity)).
    unfold choose,node,RV.resize,RV.cast,ev. cbn [evalExpr]. unfold rd in Y. rewrite C,Y.
    destruct L as [-> | [-> | ->]]; reflexivity. }
  apply (compute _ _ H 207853 64 296 568 (choose 207848 (2^64-1) (node 207843)) _ ltac:(vm_compute;reflexivity)).
  unfold choose,node,RV.resize,RV.cast,ev. cbn [evalExpr]. unfold rd in Z0. rewrite D,Z0.
  destruct L as [-> | [-> | ->]]; reflexivity.
Qed.

Lemma diff x y :
  R 104048 = value 32 x -> E (low 100014 32) = value 32 y ->
  0 <= x < 2^32 -> 0 <= y < 2^32 ->
  R 207869 = value 32 (Z.lxor x y).
Proof.
  intros A B X Y.
  apply (compute _ _ H 207869 32 827 327 (VExprBinOp VBinBXor (node 104048) (low 100014 32)) _
    ltac:(vm_compute;reflexivity)).
  unfold node,RV.resize,RV.cast,ev. cbn [evalExpr sfbits]. unfold rd in A. unfold ev in B.
  rewrite A,B.
  change (value 32 (Z.land ((Z.lxor ((x mod 2^32) mod 2^32) ((y mod 2^32) mod 2^32) mod 2^32) mod 2^32) (Z.ones 32)) =
     value 32 (Z.lxor x y)).
  pose proof (HumaStoreChecker.bitwise_bounded Z.lxor xorb x y 32 Z.lxor_spec eq_refl ltac:(lia) X Y) as Bound.
  rewrite Z.land_ones by lia. rewrite !Z.mod_mod by discriminate.
  rewrite (Z.mod_small x _ X), (Z.mod_small y _ Y), (Z.mod_small _ _ Bound). reflexivity.
Qed.
Lemma compare_mask x w :
  R 207869 = value 32 x -> R 207853 = value 64 (spec_mask w) ->
  0 <= x < 2^32 -> Z.land x (spec_mask w) = 0 -> sizes w ->
  R 207875 = value 64 0.
Proof.
  intros X M B G W.
  apply (compute _ _ H 207875 64 827 465
     (VExprBinOp VBinBAnd (join 64 32 (RV.lit 32 0) (node 207869)) (node 207853)) _
     ltac:(vm_compute; reflexivity)).
  unfold join,node,RV.resize,RV.cast,ev. cbn [evalExpr sfbits]. unfold rd in X,M. rewrite X,M.
  change (value 64
    (Z.land ((Z.land (((Z.lor 0 (x mod 2^32 mod 2^64)) mod 2^64) mod 2^64)
      (spec_mask w mod 2^64 mod 2^64) mod 2^64) mod 2^64) (Z.ones 64)) = value 64 0).
  assert (C : 0 <= x < 2^64) by (change (0<=x<18446744073709551616);lia).
  assert (D : 0 <= spec_mask w < 2^64)
    by (destruct W as [-> | [-> | ->]];vm_compute;split;congruence).
  rewrite Z.lor_0_l, !Z.mod_mod by discriminate.
  rewrite (Z.mod_small x _ B), (Z.mod_small _ _ C), (Z.mod_small _ _ D), G. reflexivity.
Qed.
End Compare.
End NativeStore.
