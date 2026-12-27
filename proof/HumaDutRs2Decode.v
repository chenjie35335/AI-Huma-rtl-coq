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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode HumaDutReadTree HumaDutReadTree20 HumaDutReadRoute.
Module Rs2Decode.
Import Bus LoadLogic LoadDecode ReadTree ReadRoute.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma enabled : store st = true -> any st (tests Decode20.enables) = true.
Proof.
  unfold store,any. rewrite !orb_true_iff. intro S. apply existsb_exists.
  destruct S as [S|[S|S]].
  - pose proof (decode_eq _ _ H 209169 198 102 8227 ltac:(vm_compute;reflexivity) ltac:(lia)) as D.
    exists 209169. split; [vm_compute;auto 30|now rewrite (bit_value _ _ _ _ D)].
  - pose proof (decode_eq _ _ H 209176 198 103 4131 ltac:(vm_compute;reflexivity) ltac:(lia)) as D.
    exists 209176. split; [vm_compute;auto 30|now rewrite (bit_value _ _ _ _ D)].
  - pose proof (decode_eq _ _ H 209190 198 104 35 ltac:(vm_compute;reflexivity) ltac:(lia)) as D.
    exists 209190. split; [vm_compute;auto 30|now rewrite (bit_value _ _ _ _ D)].
Qed.
Lemma selects : PhysicalGuard.active st -> writing st = true ->
  DutTrace.signal st 100689 1 1 /\
  DutTrace.signal st 214502 5 (bitSlice (word st 209152) 20 25).
Proof.
  intros [A _] W. unfold writing,accepted in W.
  apply andb_true_iff in W as [W S]. apply andb_true_iff in W as [I V].
  apply negb_true_iff in I. pose proof (enabled S) as E.
  pose proof (tap_bit _ _ H 209125 191 81 ltac:(vm_compute;auto)) as OK.
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as IRQ.
  assert (Sel : B 104581 true) by exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) A).
  rewrite V in OK. rewrite I in IRQ. split.
  - pose proof (ReadTree.asserted _ _ H _ Decode20.enable_rows) as T.
    change (B 65894 (any st (tests Decode20.enables))) in T. rewrite E in T.
    pose proof (tap_bit _ _ H 209449 198 117 ltac:(vm_compute;auto)) as SF.
    pose proof (tap_bit _ _ H 223448 94 947 ltac:(vm_compute;auto)) as M.
    assert (L : B 74311 true).
    { pose proof (select_bit _ _ H 74311 325 534 223448 (node 65894) (RV.lit 1 1) _ true true
        ltac:(vm_compute;reflexivity) M (good_bit _ _ _ _ T) ltac:(split;[cbn;lia|reflexivity])) as Q.
      destruct (flag st 223448);exact Q. }
    assert (K : B 74417 true).
    { pose proof (logic_mux _ _ H 74417 330 98 209449 74311 65894 _ _ _
        ltac:(vm_compute;reflexivity) SF L T) as Q.
      destruct (flag st 209449);exact Q. }
    pose proof (gate_and _ _ H 99261 335 168 209125 74417 _ _ ltac:(vm_compute;reflexivity) OK K) as G.
    pose proof (gate_and _ _ H 99862 339 650 104581 99261 _ _ ltac:(vm_compute;reflexivity) Sel G) as J.
    pose proof (gate_drop _ _ H 100689 343 486 208728 99862 _ _ ltac:(vm_compute;reflexivity) IRQ J) as R.
    exact (PhysicalGuard.field _ _ _ _ R).
  - pose proof (good_tap _ _ H 5 Decode20.field ltac:(lia)
      ltac:(vm_compute;repeat constructor;discriminate)) as T.
    pose proof (ReadTree.select _ _ H _ _ _ Decode20.projection_rows T) as G.
    rewrite (Decode20.complete st E) in G.
    exact (finish _ _ _ _ (wrap _ _ H 214502 214479 214487 214468 335 169 339 651 343 487 _
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      OK Sel IRQ G)).
Qed.
End Run.
End Rs2Decode.
