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
Module LoadFetch.
(* The fetch word at 232167 + 35*i is separate from the adjacent ROB
   instruction. Only the two parcels of the fetch word reach this decoder. *)
Definition parcel0 := Col 106599 16
  [Tap 232167 32 (Some 0) 846%nat 201%nat;
   Tap 232202 32 (Some 0) 846%nat 236%nat;
   Tap 232237 32 (Some 0) 846%nat 271%nat;
   Tap 232272 32 (Some 0) 846%nat 306%nat;
   Tap 232307 32 (Some 0) 846%nat 341%nat;
   Tap 232342 32 (Some 0) 846%nat 376%nat;
   Tap 232377 32 (Some 0) 846%nat 411%nat;
   Tap 232412 32 (Some 0) 846%nat 446%nat]
  106589 106597 362598 362599 57%nat 67%nat 95%nat 588%nat 105%nat 121%nat 294%nat 295%nat.
Lemma parcel0_checked : certified parcel0.
Proof. certify_column. Qed.
Definition parcel1 := Col 106633 16
  [Tap 232167 32 (Some 16) 846%nat 201%nat;
   Tap 232202 32 (Some 16) 846%nat 236%nat;
   Tap 232237 32 (Some 16) 846%nat 271%nat;
   Tap 232272 32 (Some 16) 846%nat 306%nat;
   Tap 232307 32 (Some 16) 846%nat 341%nat;
   Tap 232342 32 (Some 16) 846%nat 376%nat;
   Tap 232377 32 (Some 16) 846%nat 411%nat;
   Tap 232412 32 (Some 16) 846%nat 446%nat]
  106623 106628 362600 362601 57%nat 69%nat 95%nat 589%nat 105%nat 122%nat 296%nat 297%nat.
Lemma parcel1_checked : certified parcel1.
Proof. certify_column. Qed.
Definition raw st i := word st (232167 + 35 * Z.of_nat i).
Lemma parcels st i : (i < 8)%nat ->
  source st i parcel0 = bitSlice (raw st i) 0 16 /\
  source st i parcel1 = bitSlice (raw st i) 16 32.
Proof. intro I. do 8 (destruct i; [split;reflexivity|]). lia. Qed.
Lemma assemble x : 0 <= x < 2^32 ->
  parts (bitSlice x 16 32) (bitSlice x 0 16) 16 16 = x.
Proof.
  intro H. unfold parts. rewrite !bitSlice_alt by lia. unfold bitSlice'.
  change (Z.lor (Z.shiftl (((x/2^16) mod 2^16) mod 2^16) 16)
    (((x/1) mod 2^16) mod 2^16) = x).
  rewrite Z.div_1_r,!Z.mod_mod by lia.
  assert (R : 0 <= x / 2^16 < 2^16) by
    (split; [apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
  rewrite (Z.mod_small _ _ R), <- Z.shiftr_div_pow2, <- Z.ldiff_ones_r, <- Z.land_ones by lia.
  apply Z.lor_ldiff_and.
Qed.
Lemma range d st i :
  observed d st -> (i < 8)%nat -> 0 <= raw st i < 2^32.
Proof.
  intros H I.
  assert (T : located 846 (201+35*i)%nat (232167+35*Z.of_nat i) 32).
  { do 8 (destruct i; [vm_compute;split;reflexivity|]). lia. }
  destruct (typed _ _ H _ _ _ _ T) as [_ [x [B X]]].
  unfold raw,word. rewrite X. exact B.
Qed.
Theorem fetch start env snapshots k :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in let i := Slots.slot (env k) in
  PhysicalGuard.active st ->
  word st 209152 = if accepted st then raw st i else 0.
Proof.
  intros L st i [A _].
  destruct (Slots.on_trace _ _ _ _ L) as [I R].
  destruct (parcels st i I) as [P Q].
  destruct (at_edge _ _ _ _ L) as [d H].
  pose proof (R _ parcel0_checked) as X. pose proof (R _ parcel1_checked) as Y.
  unfold selected in X,Y. fold st i in X,Y. rewrite P in X. rewrite Q in Y.
  assert (Lo : good d st 16 (node 106599) (bitSlice (raw st i) 0 16)).
  { split; [exact (proj1 X)|].
    exact (read_at _ _ H 106599 16 105 121 _ ltac:(vm_compute;auto) X). }
  assert (Hi : good d st 16 (node 106633) (bitSlice (raw st i) 16 32)).
  { split; [exact (proj1 Y)|].
    exact (read_at _ _ H 106633 16 105 122 _ ltac:(vm_compute;auto) Y). }
  pose proof (combine _ _ 16 16 _ _ _ _ ltac:(lia) ltac:(lia) Hi Lo) as V.
  rewrite (assemble _ (range d st i H I)) in V.
  assert (Sel : PhysicalGuard.read d st 104581 true) by
    exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) A).
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as IRQ.
  pose proof (tap_bit _ _ H 209125 191 81 ltac:(vm_compute;auto)) as OK.
  assert (Z0 : good d st 32 (RV.lit 32 0) 0) by (split; [lia|reflexivity]).
  pose proof (mux _ _ H 209144 193 303 32 209125 (join 32 16 (node 106633) (node 106599))
    (RV.lit 32 0) _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) OK V Z0) as U.
  pose proof (mux _ _ H 209147 196 22 32 104581 (node 209144) (RV.lit 32 0)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) Sel U Z0) as D.
  pose proof (mux _ _ H 209152 197 62 32 208728 (RV.lit 32 0) (node 209147)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) IRQ Z0 D) as M.
  pose proof (proj1 (typed _ _ H 197 62 209152 32 ltac:(vm_compute;auto))) as T.
  destruct M as [_ E]. change (rd d st 209152 = value 32 (if flag st 208728 then 0 else if flag st 209125 then raw st i else 0)) in E.
  unfold word at 1. fold st in T,E. rewrite <- T,E. unfold accepted.
  destruct (flag st 208728), (flag st 209125);reflexivity.
Qed.
End LoadFetch.
