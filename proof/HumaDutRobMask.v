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
Module RobMask.
Definition bits86 := tree_of 1 (map (fun i => field i 86) Reclaim.indices).
Definition flagged st i := Z.b2z (on st i 86).
Lemma inverted x j : 0<=j<8 ->
  Z.testbit (255 - x mod 2^8) j = negb (Z.testbit x j).
Proof.
  intro J. rewrite <- Z.mod_pow2_bits_low with (n:=8) by lia.
  replace (255-x mod 2^8) with (Z.lnot (x mod 2^8) + 1*2^8) by (unfold Z.lnot;lia).
  rewrite Z.mod_add, Z.mod_pow2_bits_low,Z.lnot_spec,Z.mod_pow2_bits_low by lia. reflexivity.
Qed.
Section Run.
Variables d st:State.
Hypothesis H : observed d st.
Lemma lane i : (i<8)%nat -> good d st 1 (field i 86) (flagged st i).
Proof.
  intro I. split;[unfold flagged;destruct (on st i 86);cbn;lia|].
  exact (field_at _ _ H _ 86 I ltac:(lia)).
Qed.
Lemma mask_bit i : (i<8)%nat -> Z.testbit (word st 183665) (Z.of_nat i) = negb (on st i 86).
Proof.
  intro I.
  assert (X : packed d st 1 8 bits86 (map (flagged st) Reclaim.indices)).
  { exact (packed8 d st 1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltac:(lia)
      (lane 7 ltac:(lia)) (lane 6 ltac:(lia)) (lane 5 ltac:(lia)) (lane 4 ltac:(lia))
      (lane 3 ltac:(lia)) (lane 2 ltac:(lia)) (lane 1 ltac:(lia)) (lane 0 ltac:(lia))). }
  destruct X as (_ & _ & x & E & Bits).
  assert (P : nth_error (map (flagged st) Reclaim.indices) (7-i) = Some (flagged st i))
    by (do 8 (destruct i;[reflexivity|]);lia).
  destruct (Bits _ _ P) as [_ B]. specialize (B 0 ltac:(lia)).
  replace (0+8-(Z.of_nat (7-i)+1)*1) with (Z.of_nat i) in B by lia.
  assert (M:rd d st 183665 = value 8 (255-x mod 2^8)).
  { apply (compute _ _ H 183665 8 221 260 (VExprUniOp VUniNeg (RV.resize 8 bits86)) _
      ltac:(vm_compute;reflexivity)).
    apply resize_same;[lia|pose proof (Z.mod_pos_bound x (2^8) ltac:(lia));lia|].
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in E. rewrite E.
    change (value 8 (255-Z.land ((x mod 2^8) mod 2^8) (Z.ones 8)) = value 8 (255-x mod 2^8)).
    rewrite Z.land_ones,!Z.mod_mod by lia. reflexivity. }
  rewrite (proj1 (typed _ _ H 221 260 183665 8 ltac:(vm_compute;auto))) in M.
  unfold word at 1. rewrite M. cbn [value bits hbits zof].
  rewrite inverted,B by lia. unfold flagged. destruct (on st i 86);reflexivity.
Qed.
End Run.
Definition writes st i :=
  let r := Dest.dest st i in
  (on st i 85 && negb (exceptions st i)) && negb (CsrIrq.taken st) && negb (on st i 86) &&
    negb (r =? 0) && (r <? 32).
Theorem on_trace start env snapshots j i :
  DutTrace.legal start env snapshots j -> (i<8)%nat ->
  let st := fst (snapshots j) in
  EdgeRetire.rob_valid st i = 1 -> Dest.write st i = writes st i.
Proof.
  intros L I st E. destruct (at_edge _ _ _ _ L) as [d H].
  unfold st. rewrite (RobFlags.on_trace _ _ _ _ _ L I),(mask_bit _ _ H i I).
  fold st. unfold allowed,retire. rewrite E. reflexivity.
Qed.
End RobMask.
Print Assumptions RobMask.on_trace.
