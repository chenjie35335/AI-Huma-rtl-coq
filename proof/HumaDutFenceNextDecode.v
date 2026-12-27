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
From Huma Require Import HumaDutRobFlags HumaDutPc.
From Huma Require Import HumaDutTrapLogic.
From Huma Require Import HumaDutTrapLogic HumaDutTrapPriority HumaDutCapture
  HumaDutFenceBank HumaDutFence HumaDutEdge HumaDutPriority.
From Huma Require Import HumaDutFenceNextControl HumaDutWbBase HumaDutInput.
Module FenceDecode.
Import LoadDecode.
Definition sf_expr := join 32 25
  (tap_expr 7 (Tap 209152 32 (Some 25) 197%nat 62%nat))
  (join 25 15 (RV.lit 10 0) (tap_expr 15 (Tap 209152 32 (Some 0) 197%nat 62%nat))).
Definition sf_code st := parts (bitSlice (word st 209152) 25 32)
  (parts 0 (bitSlice (word st 209152) 0 15) 10 15) 7 25.
Definition sf_hit st := 301990003 =? (sf_code st mod 2^32).
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation E := (ev d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma sf_decoded : E sf_expr = value 32 (sf_code st).
Proof.
  unfold sf_expr,sf_code. apply (join_value d st 7 25);try lia.
  - exact (proj2 (good_tap _ _ H 7 (Tap 209152 32 (Some 25) 197%nat 62%nat)
      ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))).
  - apply (join_value d st 10 15); [lia|lia|reflexivity|].
    exact (proj2 (good_tap _ _ H 15 (Tap 209152 32 (Some 0) 197%nat 62%nat)
      ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))).
Qed.
Lemma sf_equal : B 209449 (sf_hit st).
Proof.
  apply (compute _ _ H 209449 1 198 117 (test (RV.lit 32 301990003) sf_expr)
    _ ltac:(vm_compute;reflexivity)).
  unfold test,ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. fold (ev d st). rewrite sf_decoded.
  change (E (RV.resize 1 (RV.lit 1 (Z.b2z (sf_hit st)))) = value 1 (Z.b2z (sf_hit st))).
  destruct (sf_hit st);reflexivity.
Qed.
Lemma ready : B 104581 (flag st 104581).
Proof. exact (tap_bit _ _ H 104581 105 113 ltac:(vm_compute;auto)). Qed.
Lemma step : B 209125 (flag st 209125).
Proof. exact (tap_bit _ _ H 209125 191 81 ltac:(vm_compute;auto)). Qed.
Lemma skip : B 208728 (flag st 208728).
Proof. exact (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)). Qed.
Lemma fencei : flag st 100127 = true ->
  accepted st = true /\ flag st 104581 = true /\ hit st 4111 = true.
Proof.
  pose proof (decode_eq d st H 209387 198 110 4111 ltac:(vm_compute;reflexivity) ltac:(lia)) as X.
  pose proof (gate_and d st H 99337 217 142 209125 209387 _ _ ltac:(vm_compute;reflexivity) step X) as A.
  pose proof (gate_and d st H 99930 221 662 104581 99337 _ _ ltac:(vm_compute;reflexivity) ready A) as C.
  pose proof (gate_drop d st H 100127 246 96 208728 99930 _ _ ltac:(vm_compute;reflexivity) skip C) as D.
  rewrite (ReadRoute.bit_value _ _ _ _ D). unfold accepted. rewrite !andb_true_iff. tauto.
Qed.
Lemma sfence : flag st 100130 = true ->
  accepted st = true /\ flag st 104581 = true /\ sf_hit st = true /\ flag st 74394 = true.
Proof.
  pose proof (tap_bit _ _ H 74394 104 716 ltac:(vm_compute;auto)) as X.
  pose proof (gate_and d st H 74496 217 143 209449 74394 _ _ ltac:(vm_compute;reflexivity) sf_equal X) as Y.
  pose proof (gate_and d st H 99328 221 663 209125 74496 _ _ ltac:(vm_compute;reflexivity) step Y) as A.
  pose proof (gate_and d st H 99928 246 97 104581 99328 _ _ ltac:(vm_compute;reflexivity) ready A) as C.
  pose proof (gate_drop d st H 100130 247 364 208728 99928 _ _ ltac:(vm_compute;reflexivity) skip C) as D.
  rewrite (ReadRoute.bit_value _ _ _ _ D). unfold accepted. rewrite !andb_true_iff. tauto.
Qed.
Lemma order : word st 100111 <> 0 ->
  accepted st = true /\ flag st 104581 = true /\ hit st 15 = true.
Proof.
  pose proof (decode_eq d st H 209585 198 132 15 ltac:(vm_compute;reflexivity) ltac:(lia)) as X.
  pose proof (PhysicalPc.get d st H 53555 16 217 135 ltac:(vm_compute;auto)) as W.
  assert (Z0 : good d st 16 (RV.lit 16 0) 0) by (split; [lia|reflexivity]).
  pose proof (mux d st H 53557 221 656 16 209585 (node 53555) (RV.lit 16 0) _ (word st 53555) 0
    ltac:(vm_compute;reflexivity) ltac:(lia) X W Z0) as A.
  pose proof (mux d st H 99287 246 90 16 209125 (node 53557) (RV.lit 16 0) _ _ 0
    ltac:(vm_compute;reflexivity) ltac:(lia) step A Z0) as C.
  pose proof (mux d st H 99872 247 357 16 104581 (node 99287) (RV.lit 16 0) _ _ 0
    ltac:(vm_compute;reflexivity) ltac:(lia) ready C Z0) as D.
  pose proof (mux d st H 100111 250 389 16 208728 (RV.lit 16 0) (node 99872) _ 0 _
    ltac:(vm_compute;reflexivity) ltac:(lia) skip Z0 D) as F.
  unfold accepted. unfold word at 1.
  rewrite (WbBase.observed_pin d st 100111 16 _ (proj2 F)).
  destruct (flag st 208728), (flag st 104581), (flag st 209125), (hit st 15);
    intros N; first [repeat split;reflexivity | exfalso;apply N;reflexivity].
Qed.
End Run.
End FenceDecode.
