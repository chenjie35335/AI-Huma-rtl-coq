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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutStqPack HumaDutLoadCore.
Import StqPack.
From Huma Require Import HumaDutMatchFtqLogic HumaDutMatchFtqEdge.
Import LoadLogic MatchFtqBus.
From Huma Require Import HumaDutArbBus HumaDutStqWrite.
Import ArbBus.
From Huma Require Import HumaDutPclenFifoData.
Import PclenFifoData.
From Huma Require Import HumaDutPclenFifoRead HumaDutPclenFifoMask.
Import PclenFifoRead PclenFifoMask.
Module PclenFifoBus.
Local Opaque data regs.
Lemma constant q : 0<=q<8 -> field data (257+ofs q) 8 = Some None.
Proof.
  intro X. assert (K:q=Z.of_nat (Z.to_nat q)) by lia.
  rewrite K. remember (Z.to_nat q) as i. do 8 (destruct i;[vm_compute;reflexivity|]);lia.
Qed.
Definition next q := Tap 276704 9208 (Some (ofs q)) 361 15.
Lemma ff q : 0<=q<8 -> Capture.ff 1151 (src q) (next q).
Proof.
  intro X. assert (K:q=Z.of_nat (Z.to_nat q)) by lia.
  rewrite K. remember (Z.to_nat q) as i. do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia.
Qed.
Definition en st := flag st 158771.
Definition put st q := en st && (q =? tail st).
Definition changed st := Z.lor (Z.land (word st 173324) (val st data))
  (Z.land (2^9208-1-word st 173324) (val st regs)).
Definition updated st := if en st then changed st else val st regs.
Lemma bus d st : observed d st -> word st 276704 = updated st.
Proof.
  intro H. pose proof (ArbBus.evaluate d st _ H reg_valid) as C. rewrite size_regs in C.
  pose proof (ArbBus.evaluate d st _ H data_valid) as D. rewrite size_data in D.
  pose proof (good_tap _ _ H 9208 (Tap 173324 9208 None 110 469) ltac:(lia) ltac:(vm_compute;auto)) as M.
  change (good d st 9208 (node 173324) (word st 173324)) in M.
  assert (W:0<9208) by lia.
  pose proof (wiring d st H _ _ _ _ _ _ circuit W
    (set_bits d st 9208 W _ _ _ _ (clear_bits d st 9208 W _ _ _ _ M D)
      (clear_bits d st 9208 W _ _ _ _ (MatchFtqBus.invert d st 9208 _ _ M) C))) as B.
  exact (same d st _ _ _ (LoadLogic.mux d st H 276704 361 15 9208 158771 (node 173325) (expr regs)
      _ _ _ ltac:(vm_compute;reflexivity) W
    (tap_bit d st H 158771 129 826 ltac:(vm_compute;auto)) B C)).
Qed.
Lemma cut x a n i : 0<=a -> 0<=i<n ->
  Z.testbit (StqWrite.cut x a n) i = Z.testbit x (i+a).
Proof.
  intros A I. unfold StqWrite.cut. rewrite bitSlice_alt by lia. unfold bitSlice'.
  replace (a+n-a) with n by lia. rewrite <- Z.shiftr_div_pow2 by lia.
  rewrite Z.mod_pow2_bits_low, Z.shiftr_spec by lia. reflexivity.
Qed.
Lemma new_bit d st q l : observed d st -> 0<=q<8 -> 0<=l<8 ->
  Z.testbit (val st data) (257+l+ofs q) = false.
Proof.
  intros H Q L.
  pose proof (ArbBus.slice d st data (257+ofs q) 8 None H data_valid
    ltac:(unfold ofs;lia) ltac:(lia) ltac:(rewrite size_data;unfold ofs;lia) (constant q Q)) as A.
  change (StqWrite.cut (val st data) (257+ofs q) 8 = 0) in A.
  replace (257+l+ofs q) with (l+(257+ofs q)) by lia.
  rewrite <- (cut _ (257+ofs q) 8 l ltac:(unfold ofs;lia) L),A,Z.bits_0. reflexivity.
Qed.
Lemma old_bit d st q l : observed d st -> 0<=q<8 -> 0<=l<8 ->
  Z.testbit (val st regs) (257+l+ofs q) = Z.testbit (entry st q) (257+l).
Proof.
  intros H Q L.
  pose proof (ArbBus.slice d st regs (ofs q) 1151 (Some (src q)) H reg_valid
    ltac:(unfold ofs;lia) ltac:(lia) ltac:(rewrite size_regs;unfold ofs;lia) (proj1 (field_regs _ Q))) as A.
  change (StqWrite.cut (val st regs) (ofs q) 1151 = entry st q) in A.
  rewrite <- A,cut by (unfold ofs;lia). reflexivity.
Qed.
End PclenFifoBus.
