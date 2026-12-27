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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutLoadCore HumaDutParcels.
Import Bus LoadLogic.
From Huma Require Import HumaDutWalkPorts HumaDutWalkBank0 HumaDutWalkBank1 HumaDutWalkBank2.
Import WalkPorts.
From Huma Require Import HumaDutCsrAlias HumaDutCsrPrecise HumaDutCsrExact HumaDutCsrEvent.
From Huma Require Import HumaDutPipelineWalkReverse HumaDutStoreTrace HumaStore HumaDutStoreBus HumaDutStoreDecode HumaDutStoreDecodeData.
Module PipelineStoreReverse.
Import PipelineWalkReverse.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis Act:PhysicalGuard.active st.
Hypothesis Fire:flag st 100103=true.
Lemma addr x: DutTrace.signal st 103992 32 x -> PhysicalEvent.passes st 21 -> x=word st 100104.
Proof.
 intros A P.
 pose proof (enabled d st H Act 833 84 334319 832 470 103175 832 337 103174 832 202 100103
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Fire) as G.
 exact (matched d st H 832 341 103176 43 362389 103992 100104 105 93 832 205 32 _
       ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
       A (report st 362388 362389 P (port d st H 42 334319 362388 ltac:(vm_compute;reflexivity) G))).
Qed.
Lemma zero x: rd d st 207875=value 64 x -> 0<=x<2^64 -> PhysicalEvent.passes st 23 -> x=0.
Proof.
 intros X B P.
 pose proof (enabled d st H Act 833 85 334318 832 471 103200 832 337 103174 832 202 100103
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Fire) as G.
 destruct (report st 362392 362393 P (port d st H 46 334318 362392 ltac:(vm_compute;reflexivity) G)) as [_ Y].
 rewrite (CsrAlias.driven H 827%nat 570%nat 103207 47%nat 362393 ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) in Y.
 assert (T:row_at cells 827 570=Some (eqn 103207 (VExprUniOp VUniNot (node 207875)))) by (vm_compute;reflexivity).
 assert (R:sfind 103207 st=one (Z.b2z (x=?0))).
 { rewrite <- (read_eq _ _ _ (proj1 (lookup _ _ H _ _ _ T))).
   apply (compute _ _ H _ _ _ _ _ _ T).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in X. rewrite X.
   change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (x mod 2^64=?0))))=one (Z.b2z (x=?0))).
   rewrite (Z.mod_small _ _ B). destruct (x=?0);reflexivity. }
 rewrite R in Y. destruct (Z.eqb_spec x 0);[assumption|discriminate Y].
Qed.
Local Notation R := (rd d st).
Lemma compare x w :
  R 207869 = value 32 x -> R 207853 = value 64 (spec_mask w) ->
  0 <= x < 2^32 -> sizes w ->
  R 207875 = value 64 (Z.land x (spec_mask w)).
Proof.
  intros X M B W.
  apply (compute _ _ H 207875 64 827 465
     (VExprBinOp VBinBAnd (join 64 32 (RV.lit 32 0) (node 207869)) (node 207853)) _
     ltac:(vm_compute; reflexivity)).
  unfold join,node,RV.resize,RV.cast,ev. cbn [evalExpr sfbits]. unfold rd in X,M. rewrite X,M.
  change (value 64
    (Z.land ((Z.land (((Z.lor 0 (x mod 2^32 mod 2^64)) mod 2^64) mod 2^64)
      (spec_mask w mod 2^64 mod 2^64) mod 2^64) mod 2^64) (Z.ones 64)) = value 64 (Z.land x (spec_mask w))).
  assert (C : 0 <= x < 2^64) by (change (0<=x<18446744073709551616);lia).
  assert (D : 0 <= spec_mask w < 2^64)
    by (destruct W as [-> | [-> | ->]];vm_compute;split;congruence).
  rewrite Z.lor_0_l, !Z.mod_mod by discriminate.
  rewrite (Z.mod_small x _ B), (Z.mod_small _ _ C), (Z.mod_small _ _ D). pose proof (HumaStoreChecker.bitwise_bounded Z.land andb x (spec_mask w) 64
     Z.land_spec eq_refl ltac:(lia) C D) as Bound.
  rewrite Z.land_ones by lia. rewrite !Z.mod_mod by discriminate. rewrite (Z.mod_small _ _ Bound). reflexivity.
Qed.

Lemma data x y w : DutTrace.signal st 104048 32 x ->
 StoreTrace.low_signal st 100014 64 32 y ->
 StoreTrace.low_signal st 100016 7 6 w -> sizes w ->
 PhysicalEvent.passes st 23 -> Z.land (Z.lxor x y) (spec_mask w)=0.
Proof.
 intros A B D L P.
 pose proof (StoreTrace.low_read _ _ H 279 555 100016 7 6 w ltac:(vm_compute;auto) ltac:(lia) D) as W.
 pose proof (read_at _ _ H 104048 32 105 95 x ltac:(vm_compute;auto) A) as X.
 pose proof (StoreTrace.low_read _ _ H 827 186 100014 64 32 y ltac:(vm_compute;auto) ltac:(lia) B) as Y.
 assert (Bound : 0 <= y < 2^32).
 { destruct B as [u [_ <-]]. apply Z.mod_pos_bound. lia. }
 pose proof (diff d st H _ _ X Y (proj1 A) Bound) as XOR.
 pose proof (HumaStoreChecker.bitwise_bounded Z.lxor xorb x y 32
    Z.lxor_spec eq_refl ltac:(lia) (proj1 A) Bound) as Range.
 refine (zero _ (compare _ w XOR (masks _ _ H _ W L) Range L) _ P).
 apply (HumaStoreChecker.bitwise_bounded Z.land andb _ _ _ Z.land_spec eq_refl);try lia.
 destruct L as [->|[->| ->]];vm_compute;split;congruence.
Qed.
End Circuit.
End PipelineStoreReverse.
