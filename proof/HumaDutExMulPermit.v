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
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutStatusBits HumaDutExMulResult HumaDutExMulProducer.
Module ExMulPermit.
Import StatusBits ExMulResult ExMulProducer.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma no_flush : flag st 53563 = false -> flag st 89879 = false /\ flag st 236994 = false.
Proof.
  intro N. pose proof (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) as A.
  pose proof (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) as C.
  assert (T:B 53563 (flag st 89879 || flag st 236994)).
  { apply (Frame.compute _ _ H 53563 1 288 68
        (VExprBinOp VBinLOr (node 89879) (node 236994)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in A,C.
    rewrite A,C. destruct (flag st 89879),(flag st 236994);reflexivity. }
  rewrite (ReadRoute.bit_value _ _ _ _ T) in N. now apply orb_false_iff.
Qed.
Lemma valid_word l m k : proper 1 (ReadZero.t k 193 145) ->
  drives l 1 (la (op m) (tap_expr 1 (ReadZero.t k 193 145))) ->
  B (id m) true -> field (word st (id k)) 145 1 = 1 -> flag st (id l) = true.
Proof.
  intros T A M N. pose proof (proj2 (good_tap _ _ H 1 _ ltac:(lia) T)) as V.
  change (pick st 1 (ReadZero.t k 193 145)) with (field (word st (id k)) 145 1) in V.
  rewrite N in V. exact (ReadRoute.bit_value _ _ _ true (logical _ _ H _ _ _ true true A M V)).
Qed.
Lemma permit0 : flag st PhysicalGuard.running = true -> flag st 53563 = false ->
  flag st 56672 = true -> field (word st 53201) 145 1 = 1 -> permitted st lane0.
Proof.
  intros R N C D. destruct (no_flush N) as [A B0].
  pose proof (tap_bit _ _ H 52768 296 94 ltac:(vm_compute;auto)) as X.
  pose proof (tap_bit _ _ H 52753 296 93 ltac:(vm_compute;auto)) as Y.
  pose proof (tap_bit _ _ H 56672 339 143 ltac:(vm_compute;auto)) as Z. rewrite C in Z.
  assert (U:B 53196 true).
  { apply (Frame.compute _ _ H 53196 1 343 2
      (VExprUniOp VUniOr (join 3 2 (node 52768) (join 2 1 (node 52753) (node 56672)))) 1
      ltac:(vm_compute;reflexivity)).
    unfold ev,node,join,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in X,Y,Z.
    rewrite X,Y,Z. destruct (flag st 52768),(flag st 52753);reflexivity. }
  assert (V:flag st 53434 = true).
  { exact (valid_word (L 53434 382 260) (L 53196 343 2) (L 53201 380 774)
      ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;reflexivity) U D). }
  split;[exact R|]. unfold ArbKill.keep.
  change (negb (flag st 89879) && flag st 53434 && (field (word st 53201) 145 1 =? 1)
    && negb (flag st 236994 && negb (Z.land (field (word st 53201) 113 32) (word st 165934) =? 0)) = true).
  rewrite A,B0,V,D. reflexivity.
Qed.
Lemma permit2 : flag st PhysicalGuard.running = true -> flag st 53563 = false ->
  flag st 56756 = true -> field (word st 53218) 145 1 = 1 -> permitted st lane2.
Proof.
  intros R N C D. destruct (no_flush N) as [A B0].
  pose proof (tap_bit _ _ H 52840 296 98 ltac:(vm_compute;auto)) as Y.
  pose proof (tap_bit _ _ H 56756 339 154 ltac:(vm_compute;auto)) as Z. rewrite C in Z.
  assert (U:B 53215 true).
  { apply (Frame.compute _ _ H 53215 1 343 5
      (VExprUniOp VUniOr (join 2 1 (node 52840) (node 56756))) 1 ltac:(vm_compute;reflexivity)).
    unfold ev,node,join,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in Y,Z.
    rewrite Y,Z. destruct (flag st 52840);reflexivity. }
  assert (V:flag st 53441 = true).
  { exact (valid_word (L 53441 381 35) (L 53215 343 5) (L 53218 379 186)
      ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;reflexivity) U D). }
  split;[exact R|]. unfold ArbKill.keep.
  change (negb (flag st 89879) && flag st 53441 && (field (word st 53218) 145 1 =? 1)
    && negb (flag st 236994 && negb (Z.land (field (word st 53218) 113 32) (word st 165934) =? 0)) = true).
  rewrite A,B0,V,D. reflexivity.
Qed.
End Run.
End ExMulPermit.
