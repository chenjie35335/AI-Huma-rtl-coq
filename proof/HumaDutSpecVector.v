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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutPc HumaDutStateNextMap.
From Huma Require HumaStoreChecker.
From Huma Require Import HumaDutStateNextBundlePins.
From Huma Require Import HumaDutSpecMap HumaDutSpecPins HumaDutStateNextBundle HumaDutMoveSample.
Module SpecVector.
Import StateNextRat StateNextBundlePins SpecPins.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma grouped_tree n i : (i+2^n<=32)%nat ->
  packed d st 7 (7*2^(Z.of_nat n)) (tree n i) (map (word st) (blocks n i)).
Proof.
  revert i. induction n as [|n IH];intros i I.
  - pose proof (PhysicalPc.get d st H _ _ _ _ (positions i ltac:(cbn in I;lia))) as [X V].
    exact (leaf d st 7 (op (SpecMap.next_pin i)) _ ltac:(lia) X V).
  - rewrite Nat.pow_succ_r' in I. cbn [tree blocks]. rewrite map_app.
    replace (7*2^Z.of_nat (S n)) with (2*(7*2^Z.of_nat n))
       by (rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;lia).
    apply branch;[|apply IH;lia|apply IH;lia].
    change (0 < 7 * (Z.of_nat 2)^Z.of_nat n < 2^32). rewrite <- Nat2Z.inj_pow.
    assert ((0<2^n)%nat) by (pose proof (Nat.pow_nonzero 2 n ltac:(lia));lia). lia.
Qed.
Lemma architectural:exists a,good d st 231 grouped a.
Proof.
  destruct (StateNextBundle.grouped_tree d st H 5 0 ltac:(cbn;lia)) as [_ [_ [v [E Bits]]]].
  change (ev d st (StateNextBundlePins.tree 5 0) = value 224 v) in E.
  pose proof (PhysicalPc.get d st H _ _ _ _ (StateNextBundlePins.positions 32 ltac:(lia))) as [X F].
  pose proof (join_value d st 7 224 (op (tag_pin 32)) _ _ _ ltac:(lia) ltac:(lia) F E) as J.
  change (ev d st grouped = value 231 (parts (word st (id (tag_pin 32))) v 7 224)) in J.
  assert (C : 0<=parts (word st (id (tag_pin 32))) v 7 224<2^231).
  { unfold parts. apply HumaStoreChecker.bitwise_bounded with (bits_op:=orb);
       try exact Z.lor_spec;try reflexivity;try lia.
    - rewrite Z.shiftl_mul_pow2 by lia. pose proof (Z.mod_pos_bound (word st (id (tag_pin 32))) (2^7) ltac:(lia)). lia.
    - pose proof (Z.mod_pos_bound v (2^224) ltac:(lia)). lia. }
 eexists. exact (conj C J).
Qed.
Lemma ordinary r k : 0<=r<32 ->
 nth_error (blocks 5 0) (Z.to_nat (31-r))=Some k ->
 exists a, good d st 231 normal a /\ bitSlice a (7*r) (7*r+7)=word st k.
Proof. intros K A.
  destruct (grouped_tree 5 0 ltac:(cbn;lia)) as [_ [_ [v [E Bits]]]].
  change (ev d st (tree 5 0) = value 224 v) in E.
  pose proof (PhysicalPc.get d st H _ _ _ _ (positions 32 ltac:(lia))) as [X F].
  pose proof (join_value d st 7 224 (op (SpecMap.next_pin 32)) _ _ _ ltac:(lia) ltac:(lia) F E) as J.
  change (ev d st normal = value 231 (parts (word st (id (SpecMap.next_pin 32))) v 7 224)) in J.
  assert (C : 0<=parts (word st (id (SpecMap.next_pin 32))) v 7 224<2^231).
  { unfold parts. apply HumaStoreChecker.bitwise_bounded with (bits_op:=orb);
       try exact Z.lor_spec;try reflexivity;try lia.
    - rewrite Z.shiftl_mul_pow2 by lia. pose proof (Z.mod_pos_bound (word st (id (SpecMap.next_pin 32))) (2^7) ltac:(lia)). lia.
    - pose proof (Z.mod_pos_bound v (2^224) ltac:(lia)). lia. }
 eexists. split;[exact (conj C J)|].
  assert (N : nth_error (map (word st) (blocks 5 0)) (Z.to_nat (31-r)) = Some (word st k)).
  { exact (List.map_nth_error _ _ _ A). }
  destruct (Bits _ _ N) as [B G].
  change (bitSlice (parts (word st (id (SpecMap.next_pin 32))) v 7 224) (7*r) (7*r+7) = word st k).
  rewrite bitSlice_alt by lia. unfold bitSlice'. replace (7*r+7-7*r) with 7 by lia.
  apply Z.bits_inj. intro j. destruct (Z_lt_ge_dec j 7).
  - rewrite Z.mod_pow2_bits_low by lia. destruct (Z_lt_ge_dec j 0).
    + now rewrite !Z.testbit_neg_r by lia.
    + rewrite <- Z.shiftr_div_pow2, Z.shiftr_spec by lia. unfold parts.
      rewrite Z.lor_spec,Z.shiftl_spec_low,Z.mod_pow2_bits_low by lia.
      rewrite <- (G j ltac:(lia)). rewrite Z2Nat.id by lia. cbn [orb]. f_equal.
      change (7 * 2 ^ Z.of_nat 5) with 224. lia.
  - rewrite Z.mod_pow2_bits_high by lia. rewrite <- (Z.mod_small _ _ B) at 1.
    now rewrite Z.mod_pow2_bits_high by lia.
Qed.
End Run.
End SpecVector.

