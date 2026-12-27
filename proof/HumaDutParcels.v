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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutLoadFetch HumaDutSlotsBank0
  HumaDutCapture HumaDutCapture0 HumaDutFetchLine HumaDutPriority HumaDutEdgeRetire.
Import Bus LoadFetch.
Module Parcels.
Lemma report d st p n k j v e :
  observed d st ->
  row_at cells p n = Some (eqn k e) ->
  row_at outputs 0 j = Some (eqn v (node k)) ->
  boundary d st e -> DutTrace.signal st v 1 1.
Proof.
  intros H C O B. pose proof (compute _ _ H _ _ _ _ _ _ C (boundary_pass _ _ _ B)) as R.
  split;[cbn;lia|]. apply (NS.driver_value _ _ _ _ _ _ _ (expose _ _ H) O eq_refl
    (output_decl _ _ H _ _ _ O)).
  unfold NS.rhs,eqn,node,RV.resize,RV.cast. cbn [RV.rhs evalExpr]. exact
    (Pack.resize_same d st 1 (node k) 1 ltac:(lia) ltac:(cbn;lia) R).
Qed.
Definition half off := Tap 104611 32 (Some off) 105 114.
Theorem compare start env snapshots k :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in let i := Slots.slot (env k) in
  source st i instruction = raw st i ->
  DutTrace.signal st 362347 1 1 /\ DutTrace.signal st 362349 1 1.
Proof.
  intros L st i Match. destruct (Slots.on_trace _ _ _ _ L) as [I S].
  destruct (at_edge _ _ _ _ L) as [d H].
  destruct (parcels st i I) as [P Q].
  pose proof (read_at _ _ H 106599 16 105 121 _ ltac:(vm_compute;auto) (S _ parcel0_checked)) as X.
  pose proof (read_at _ _ H 106633 16 105 122 _ ltac:(vm_compute;auto) (S _ parcel1_checked)) as Y.
  fold st i in X,Y. rewrite P in X. rewrite Q in Y.
  assert (J : word st 104611 = raw st i).
  { rewrite <- Match. unfold word. pose proof (proj2 (S _ instruction_checked)) as U. change (sfind 104611 st = value 32 (source st i instruction)) in U. rewrite U. reflexivity. }
  pose proof (proj2 (good_tap _ _ H 16 (half 0) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate))) as A.
  pose proof (proj2 (good_tap _ _ H 16 (half 16) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate))) as B.
  change (ev d st (tap_expr 16 (half 0)) = value 16 (bitSlice (word st 104611) 0 16)) in A.
  change (ev d st (tap_expr 16 (half 16)) = value 16 (bitSlice (word st 104611) 16 32)) in B.
  rewrite J in A,B. split.
  - apply (report _ _ 109 912 102878 1 362347 (test (tap_expr 16 (half 0)) (node 106599))
      H ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)).
    exists (bits 16 (bitSlice (raw st i) 0 16)),(bits 16 (bitSlice (raw st i) 0 16)).
    exact (conj A (conj X eq_refl)).
  - apply (report _ _ 109 913 102887 3 362349 (test (tap_expr 16 (half 16)) (node 106633))
      H ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)).
    exists (bits 16 (bitSlice (raw st i) 16 32)),(bits 16 (bitSlice (raw st i) 16 32)).
    exact (conj B (conj Y eq_refl)).
Qed.
End Parcels.
