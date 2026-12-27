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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode HumaDutLoadAddress.
Import LoadLogic LoadDecode LoadAddress.
Module StoreDecode.
Definition enabled st := writing st && negb (fault st).
Definition size st := if hit st 8227 then 32 else if hit st 4131 then 16 else 8.
Definition size_out st := if writing st then size st else 0.
(* The fault path reports the VA. The guard only compares the translated
   address and width when the access itself is enabled. *)
Definition address_out st :=
  if writing st then (if fault st then va st else address st) else 0.
Lemma width_ok st : store st = true -> raw_size st = size st.
Proof.
  unfold store,raw_size,size.
  destruct (hit st 8227), (hit st 4131), (hit st 35); auto;discriminate.
Qed.
Lemma width_range st : 0 <= size st < 2^6.
Proof. unfold size. destruct (hit st 8227), (hit st 4131);lia. Qed.
Section Logic.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation G := (good d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma signal k w x : G w (node k) x -> DutTrace.signal st k w x.
Proof.
  intros [R X]. split;[exact R|]. unfold ev,node in X. cbn [evalExpr] in X.
  unfold wfind,declfind in X. cbn [hpos] in X.
  destruct (haccessO d k); [exact X|discriminate].
Qed.
Lemma physical :
  PhysicalGuard.active st ->
  DutTrace.signal st 100103 1 (Z.b2z (enabled st)) /\
  DutTrace.signal st 100104 32 (address_out st) /\
  DutTrace.signal st 100016 7 (size_out st).
Proof.
  intro Act. destruct (decode_paths _ _ H Act) as (M & W & F & _ & _ & T).
  assert (S : B 104581 true) by
    exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) (proj1 Act)).
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as I.
  split.
  { pose proof (gate_neg _ _ H 18873 830 386 7237 _ ltac:(vm_compute;reflexivity) F) as N.
    pose proof (gate_and _ _ H 99404 830 865 213086 18873 _ _ ltac:(vm_compute;reflexivity) W N) as A.
    pose proof (gate_and _ _ H 99462 831 146 209290 99404 _ _ ltac:(vm_compute;reflexivity) M A) as C.
    pose proof (gate_and _ _ H 99962 831 422 104581 99462 _ _ ltac:(vm_compute;reflexivity) S C) as D.
    pose proof (gate_drop _ _ H 100103 832 202 208728 99962 _ _ ltac:(vm_compute;reflexivity) I D) as X.
    apply (PhysicalGuard.field d st). revert X. unfold enabled,failed,writing,memory,accepted.
    destruct (flag st 208728), (flag st 209125), (store st), (load st), (fault st);auto. }
  split; apply signal.
  - assert (Z0 : G 32 (RV.lit 32 0) 0) by (split; [lia|reflexivity]).
    assert (X : G 32 (node 212615) (va st)) by
      exact (good_tap _ _ H 32 (Tap 212615 32 None 827%nat 875%nat)
        ltac:(lia) ltac:(vm_compute;auto)).
    pose proof (mux _ _ H 83643 830 387 32 7237 (node 212615) (node 83630) _ _ _
      ltac:(vm_compute;reflexivity) ltac:(lia) F X (mapped _ _ H)) as J.
    pose proof (mux _ _ H 83708 830 868 32 213086 (node 83643) (RV.lit 32 0) _ _ _
      ltac:(vm_compute;reflexivity) ltac:(lia) W J Z0) as K.
    pose proof (mux _ _ H 83721 831 149 32 209290 (node 83708) (RV.lit 32 0) _ _ _
      ltac:(vm_compute;reflexivity) ltac:(lia) M K Z0) as U.
    pose proof (mux _ _ H 83734 831 425 32 104581 (node 83721) (RV.lit 32 0) _ _ _
      ltac:(vm_compute;reflexivity) ltac:(lia) S U Z0) as V.
    pose proof (mux _ _ H 100104 832 205 32 208728 (RV.lit 32 0) (node 83734) _ _ _
      ltac:(vm_compute;reflexivity) ltac:(lia) I Z0 V) as Y.
    revert Y. unfold address_out,failed,writing,memory,accepted.
    destruct (flag st 208728), (flag st 209125), (store st), (load st); intros X0;exact X0.
  - assert (Z0 : G 7 (RV.lit 7 0) 0) by (split; [lia|reflexivity]).
    pose proof (mux _ _ H 99405 270 467 7 213086 (node 209380) (RV.lit 7 0) _ _ _
      ltac:(vm_compute;reflexivity) ltac:(lia) W T Z0) as K.
    pose proof (mux _ _ H 99463 277 136 7 209290 (node 99405) (RV.lit 7 0) _ _ _
      ltac:(vm_compute;reflexivity) ltac:(lia) M K Z0) as U.
    pose proof (mux _ _ H 99974 278 698 7 104581 (node 99463) (RV.lit 7 0) _ _ _
      ltac:(vm_compute;reflexivity) ltac:(lia) S U Z0) as V.
    pose proof (mux _ _ H 100016 279 555 7 208728 (RV.lit 7 0) (node 99974) _ _ _
      ltac:(vm_compute;reflexivity) ltac:(lia) I Z0 V) as Y.
    revert Y. unfold size_out,writing,memory,accepted.
    destruct (store st) eqn:E; [rewrite (width_ok _ E)|];
      destruct (flag st 208728), (flag st 209125), (load st);intros X0;exact X0.
Qed.
End Logic.
Theorem trace start env snapshots k :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in PhysicalGuard.active st ->
  DutTrace.signal st 100103 1 (Z.b2z (enabled st)) /\
  (enabled st = true ->
    DutTrace.signal st 100104 32 (address st) /\
    DutTrace.signal st 100016 7 (size st)).
Proof.
  intros L st A. destruct (at_edge _ _ _ _ L) as [d H].
  destruct (physical d st H A) as [E [P T]]. split; [exact E|].
  unfold enabled. rewrite andb_true_iff, negb_true_iff. intros [W F].
  unfold address_out,size_out in *. now rewrite W,F in P; rewrite W in T.
Qed.
End StoreDecode.
