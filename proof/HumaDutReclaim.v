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
Module Reclaim.
Definition eligible i := nth i [183198;183243;183286;183334;183380;183434;183494;183571] 0.
Definition before i := nth i [183191;183237;183279;183326;183378;183424;183487;183551] 0.
Definition enabled st i :=
  flag st (before i) && negb (CsrIrq.taken st) && Z.testbit (word st 183665) (Z.of_nat i).
Definition indices := [7;6;5;4;3;2;1;0]%nat.
Definition bus := tree_of 1 (map (fun i => node (eligible i)) indices).
Definition slot_bit st i := Z.b2z (flag st (before i) && negb (CsrIrq.taken st)).
Lemma extract x n : 0 <= n -> (bitSlice x n (n+1) =? 1) = Z.testbit x n.
Proof.
  intro N. pose proof (bitSlice_bounds n (n+1) x) as B.
  replace (Z.max 0 (n+1-n)) with 1 in B by lia.
  assert (K : Z.testbit (bitSlice x n (n+1)) 0 = Z.testbit x n).
  { unfold bitSlice. rewrite Z.land_spec,Z.shiftr_spec by lia.
    replace (n+1-n) with 1 by lia. rewrite Z.add_0_l. apply andb_true_r. }
  rewrite <- K. change (0<=bitSlice x n (n+1)<2) in B.
  assert (bitSlice x n (n+1)=0 \/ bitSlice x n (n+1)=1) as [-> | ->] by lia;reflexivity.
Qed.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Lemma checked i : (i<8)%nat ->
  located 302 (851+i) (before i) 1 /\
  row_at cells 306 (522+i) = Some (PhysicalGuard.gate (eligible i) (before i) 183561).
Proof. do 8 (destruct i;[intros;vm_compute;repeat constructor|]). lia. Qed.
Lemma lane i : (i<8)%nat -> good d st 1 (node (eligible i)) (slot_bit st i).
Proof.
  intro I. destruct (checked i I) as [A B].
  pose proof (gate_neg d st H 183561 121 365 58447 _ ltac:(vm_compute;reflexivity)
    (proj1 (CsrIrq.actual d st H))) as T.
  split;[unfold slot_bit;destruct (_ && _);cbn;lia|].
  exact (gate_and d st H _ _ _ _ _ _ _ B (tap_bit _ _ H _ _ _ A) T).
Qed.
Lemma packed_bus : packed d st 1 8 bus (map (slot_bit st) indices).
Proof.
  exact (packed8 d st 1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltac:(lia)
    (lane 7 ltac:(lia)) (lane 6 ltac:(lia)) (lane 5 ltac:(lia)) (lane 4 ltac:(lia))
    (lane 3 ltac:(lia)) (lane 2 ltac:(lia)) (lane 1 ltac:(lia)) (lane 0 ltac:(lia))).
Qed.
Lemma permission i : (i<8)%nat ->
   (bitSlice (word st 183667) (Z.of_nat i) (Z.of_nat i + 1) =? 1) = enabled st i.
Proof.
  intro I. destruct packed_bus as (_ & _ & x & E & Bits).
  assert (P : nth_error (map (slot_bit st) indices) (7-i) = Some (slot_bit st i))
    by (do 8 (destruct i;[reflexivity|]);lia).
  destruct (Bits _ _ P) as [_ B]. specialize (B 0 ltac:(lia)).
  replace (0+8-(Z.of_nat (7-i)+1)*1) with (Z.of_nat i) in B by lia.
  assert (F : rd d st 183665 = value 8 (word st 183665)) by
    exact (proj2 (pin_ok d st H (Result.P 183665 221 260) 8 ltac:(lia) ltac:(vm_compute;auto))).
  assert (Y : rd d st 183667 = value 8
    (Z.land (x mod 2^8) ((word st 183665) mod 2^8))).
  { apply (compute _ _ H 183667 8 309 303 (VExprBinOp VBinBAnd bus (node 183665)) _
      ltac:(vm_compute;reflexivity)).
    apply resize_same;[lia| |].
    - apply (HumaStoreChecker.bitwise_bounded Z.land andb _ _ _ Z.land_spec eq_refl);
      try apply Z.land_spec;try reflexivity;try lia;apply Z.mod_pos_bound;lia.
    - unfold ev,node. cbn [evalExpr]. unfold ev in E. unfold rd in F. rewrite E,F.
      change (value 8 (Z.land ((x mod 2^8) mod 2^8) ((word st 183665 mod 2^8) mod 2^8)) =
        value 8 (Z.land (x mod 2^8) (word st 183665 mod 2^8))). now rewrite !Zmod_mod. }
  rewrite (proj1 (typed _ _ H 309 303 183667 8 ltac:(vm_compute;auto))) in Y.
  rewrite extract by lia. unfold word at 1. rewrite Y. cbn [value bits hbits zof].
  rewrite Z.land_spec, !Z.mod_pow2_bits_low, B by lia.
  unfold slot_bit,enabled. destruct (flag st (before i) && negb (CsrIrq.taken st));reflexivity.
Qed.
End Run.
End Reclaim.
