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
From Huma Require Import HumaDutRobFlags HumaDutEdge.
Import RobFlags.
From Huma Require Import HumaDutRobMask.
Module CsrPathFreeClaim.
Import Reclaim.
Definition alloc st i:=enabled st i && negb (on st i 87).
Definition flags n := tree_of 1 (map (fun i=>field i n) indices).
Definition lane_val st n i:=Z.b2z (on st i n).
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma packed_flag i n:(i<8)%nat -> n=86 \/ n=87 ->
 exists x,ev d st (flags n)=value 8 x /\ Z.testbit x (Z.of_nat i)=on st i n.
Proof.
 intros I N.
 assert (lane:forall j,(j<8)%nat -> good d st 1 (field j n) (lane_val st n j)).
 { intros j J. split;[unfold lane_val;destruct (on st j n);cbn;lia|].
   exact (field_at _ _ H _ n J ltac:(lia)). }
  assert (X : packed d st 1 8 (flags n) (map (lane_val st n) Reclaim.indices)).
  { exact (packed8 d st 1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltac:(lia)
      (lane 7%nat ltac:(lia)) (lane 6%nat ltac:(lia)) (lane 5%nat ltac:(lia)) (lane 4%nat ltac:(lia))
      (lane 3%nat ltac:(lia)) (lane 2%nat ltac:(lia)) (lane 1%nat ltac:(lia)) (lane 0%nat ltac:(lia))). }
  destruct X as (_ & _ & x & E & Bits).
  assert (P : nth_error (map (lane_val st n) Reclaim.indices) (7-i) = Some (lane_val st n i))
    by (do 8 (destruct i;[reflexivity|]);lia).
  destruct (Bits _ _ P) as [_ B]. specialize (B 0 ltac:(lia)).
  replace (0+8-(Z.of_nat (7-i)+1)*1) with (Z.of_nat i) in B by lia.
 exists x. split;[exact E|]. rewrite B. unfold lane_val. destruct (on st i n);reflexivity.
Qed.
Lemma mask_bit i:(i<8)%nat -> Z.testbit (word st 183614) (Z.of_nat i)=
 negb (on st i 87 || on st i 86).
Proof.
 intro I. destruct (packed_flag i 87 I (or_intror eq_refl)) as (x&E&B).
 destruct (packed_flag i 86 I (or_introl eq_refl)) as (y&F&C).
 assert (M:rd d st 183647=value 8 (Z.lor (x mod 2^8) (y mod 2^8))).
 { apply (compute _ _ H 183647 8 221 259 (VExprBinOp VBinBOr (flags 87) (flags 86)) _
      ltac:(vm_compute;reflexivity)).
   apply resize_same;[lia| |].
   - apply (HumaStoreChecker.bitwise_bounded Z.lor orb _ _ _ Z.lor_spec eq_refl);try lia;apply Z.mod_pos_bound;lia.
   - unfold ev. cbn [evalExpr]. unfold ev in E,F. rewrite E,F.
     change (value 8 (Z.lor ((x mod 2^8) mod 2^8) ((y mod 2^8) mod 2^8))=value 8 (Z.lor (x mod 2^8) (y mod 2^8))).
     now rewrite !Zmod_mod. }
 set (z:=Z.lor (x mod 2^8) (y mod 2^8)) in *.
  assert (V:rd d st 183614 = value 8 (255-z mod 2^8)).
  { apply (compute _ _ H 183614 8 246 2 (VExprUniOp VUniNeg (RV.resize 8 (node 183647))) _
      ltac:(vm_compute;reflexivity)).
    apply resize_same;[lia|pose proof (Z.mod_pos_bound z (2^8) ltac:(lia));lia|].
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in M. rewrite M.
    change (value 8 (255-Z.land ((z mod 2^8) mod 2^8) (Z.ones 8)) = value 8 (255-z mod 2^8)).
    rewrite Z.land_ones,!Z.mod_mod by lia. reflexivity. }
  rewrite (proj1 (typed _ _ H 246 2 183614 8 ltac:(vm_compute;auto))) in V.
  unfold word at 1. rewrite V. cbn [value bits hbits zof].
 rewrite RobMask.inverted by lia. unfold z. rewrite Z.lor_spec,!Z.mod_pow2_bits_low,B,C by lia. reflexivity.
Qed.
Lemma permission i : (i<8)%nat ->
   (bitSlice (word st 183617) (Z.of_nat i) (Z.of_nat i + 1) =? 1) = alloc st i.
Proof.
  intro I. destruct (packed_bus _ _ H) as (_ & _ & x & E & Bits).
  assert (P : nth_error (map (slot_bit st) indices) (7-i) = Some (slot_bit st i))
    by (do 8 (destruct i;[reflexivity|]);lia).
  destruct (Bits _ _ P) as [_ B]. specialize (B 0 ltac:(lia)).
  replace (0+8-(Z.of_nat (7-i)+1)*1) with (Z.of_nat i) in B by lia.
  assert (F : rd d st 183614 = value 8 (word st 183614)) by
    exact (proj2 (pin_ok d st H (Result.P 183614 246 2) 8 ltac:(lia) ltac:(vm_compute;auto))).
  assert (Y : rd d st 183617 = value 8
    (Z.land (x mod 2^8) ((word st 183614) mod 2^8))).
  { apply (compute _ _ H 183617 8 309 302 (VExprBinOp VBinBAnd bus (node 183614)) _
      ltac:(vm_compute;reflexivity)).
    apply resize_same;[lia| |].
    - apply (HumaStoreChecker.bitwise_bounded Z.land andb _ _ _ Z.land_spec eq_refl);
      try apply Z.land_spec;try reflexivity;try lia;apply Z.mod_pos_bound;lia.
    - unfold ev,node. cbn [evalExpr]. unfold ev in E. unfold rd in F. rewrite E,F.
      change (value 8 (Z.land ((x mod 2^8) mod 2^8) ((word st 183614 mod 2^8) mod 2^8)) =
        value 8 (Z.land (x mod 2^8) (word st 183614 mod 2^8))). now rewrite !Zmod_mod. }
  rewrite (proj1 (typed _ _ H 309 302 183617 8 ltac:(vm_compute;auto))) in Y.
  rewrite extract by lia. unfold word at 1. rewrite Y. cbn [value bits hbits zof].
  rewrite Z.land_spec, !Z.mod_pow2_bits_low, B by lia.
  unfold slot_bit,alloc,enabled. rewrite (mask_bit i I),(RobMask.mask_bit _ _ H _ I).
  destruct (flag st (before i) && negb (CsrIrq.taken st)),(on st i 86),(on st i 87);reflexivity.
Qed.
End Run.
End CsrPathFreeClaim.
