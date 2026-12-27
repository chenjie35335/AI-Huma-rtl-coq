From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
Module ArbMarks.
Section Circuit.
Variables d st:State.
Definition mark n e b := exists z, ev d st e = value n z /\ 0<=z<2^n /\ negb (z =? 0) = b.
Lemma one e b : ev d st e = value 1 (Z.b2z b) -> mark 1 e b.
Proof. intro V. exists (Z.b2z b). split;[exact V|]. destruct b;vm_compute;repeat split;discriminate. Qed.
Lemma pair w n e f a b : 0<w -> 0<n<2^32 ->
  mark w e a -> mark n f b -> mark (w+n) (join (w+n) n e f) (a || b).
Proof.
  intros W N [x [E [X <-]]] [y [F [Y <-]]].
  exists (parts x y w n). split;[exact (join_value _ _ _ _ _ _ _ _ W N E F)|].
  unfold parts. rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y),Z.shiftl_mul_pow2 by lia.
  assert (P:0<2^n) by (apply Z.pow_pos_nonneg;lia).
  assert (R:0<2^w) by (apply Z.pow_pos_nonneg;lia).
  assert (L:0<=x*2^n<2^(w+n)) by (rewrite Z.pow_add_r by lia;nia).
  assert (M:0<=y<2^(w+n)) by (rewrite Z.pow_add_r by lia;nia).
  split.
  - assert (D:Z.lor (x*2^n) y mod 2^(w+n) = Z.lor (x*2^n) y).
    { rewrite <- Z.land_ones,Z.land_lor_distr_l,!Z.land_ones,(Z.mod_small _ _ L),(Z.mod_small _ _ M) by lia.
      reflexivity. }
    rewrite <- D. apply Z.mod_pos_bound. apply Z.pow_pos_nonneg;lia.
  - apply Bool.eq_true_iff_eq. rewrite orb_true_iff,!negb_true_iff,!Z.eqb_neq.
    rewrite Z.lor_eq_0_iff. nia.
Qed.
End Circuit.
End ArbMarks.
