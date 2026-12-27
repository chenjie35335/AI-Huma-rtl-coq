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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutLoadAddress.
Import StqUpdate LoadLogic.
Module StqWrite.
Local Opaque StqUpdate.all.
Definition cut x o n := bitSlice x o (o+n).
Lemma cut_split a b w n i l :
  0 < n -> 0 <= i -> 0 < l -> i+l <= w+n -> (i+l <= n \/ n <= i) ->
  cut (parts a b w n) i l = if i <? n then cut b i l else cut a (i-n) l.
Proof.
  intros K I L W D. unfold cut,parts. destruct (i <? n) eqn:H;
    [apply Z.ltb_lt in H|apply Z.ltb_ge in H];
    rewrite !bitSlice_alt by lia;unfold bitSlice';
    replace (i+l-i) with l by lia;try replace (i-n+l-(i-n)) with l by lia;
    rewrite <- !Z.shiftr_div_pow2 by lia;
    apply Z.bits_inj;intro j;destruct (Z_lt_ge_dec j 0);
    try (now rewrite !Z.testbit_neg_r by lia);
    destruct (Z_lt_ge_dec j l);try (now rewrite !Z.mod_pow2_bits_high by lia);
    rewrite !Z.mod_pow2_bits_low,!Z.shiftr_spec,Z.lor_spec by lia.
  - rewrite Z.shiftl_spec_low,Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite Z.shiftl_spec,(Z.mod_pow2_bits_high b) by lia.
    rewrite Z.mod_pow2_bits_low,orb_false_r by lia. f_equal. lia.
Qed.
Lemma cut_zero x n : 0 < n -> cut x 0 n = x mod 2^n.
Proof.
  intro N. unfold cut. rewrite bitSlice_alt by lia. unfold bitSlice'.
  now rewrite Z.add_0_l,Z.sub_0_r,Z.pow_0_r,Z.div_1_r.
Qed.
Definition flag_of st p := flag st (id p).
Definition grab st p o n := cut (word st (id p)) o n.
Definition data_in st t :=
  if flag_of st (alloc t) then Some 0
  else if flag_of st (std t) then Some (grab st (std_payload t) 0 32) else None.
Definition pa_in st t :=
  if flag_of st (alloc t) then Some 0
  else if flag_of st (response t) then Some (grab st (response_payload t) 1 32)
  else if flag_of st (sta t) then Some 0 else None.
Definition func_in st t :=
  if flag_of st (alloc t) then Some (grab st (fresh t) 0 3)
  else if flag_of st (sta t) then Some (grab st (sta_payload t) 1 3) else None.
Definition update_value (x:option Z) prev := match x with Some v => v | None => prev end.
Definition next st t a b c :=
  if flag_of st (alloc t) then parts 0 (parts (grab st (fresh t) 0 3) 0 3 7) 96 10
  else parts (word st (id (virtual t))) (parts (parts a b 32 32)
    (parts c (word st (id (tag t))) 3 7) 64 10) 32 74.
Definition current st q d := word st (base q + d).
Definition data_d st q t :=
  if flag_of st (std t) then grab st (std_payload t) 0 32 else current st q 2.
Definition pa_d st q t :=
  if flag_of st (response t) then grab st (response_payload t) 1 32
  else if flag_of st (sta t) then 0 else current st q 12.
Definition func_d st q t :=
  if flag_of st (sta t) then grab st (sta_payload t) 1 3 else current st q 6.
Definition packed_d st q t := next st t (pa_d st q t) (data_d st q t) (func_d st q t).
Lemma slices st q t :
  cut (packed_d st q t) 10 32 = update_value (data_in st t) (current st q 2) mod 2^32 /\
  cut (packed_d st q t) 42 32 = update_value (pa_in st t) (current st q 12) mod 2^32 /\
  cut (packed_d st q t) 7 3 = update_value (func_in st t) (current st q 6) mod 2^3.
Proof.
  unfold packed_d,next,data_in,pa_in,func_in.
  destruct (flag_of st (alloc t));
    repeat (rewrite cut_split by lia;
      cbv [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double]);
    repeat rewrite cut_zero by lia;unfold pa_d,func_d,data_d;
    destruct (flag_of st (sta t)),(flag_of st (std t)),(flag_of st (response t));repeat split;reflexivity.
Qed.
Section Path.
Variables d st after : State.
Hypothesis H : observed d st.
Hypothesis U : DutEdge.updates d st after.
Local Notation G := (good d st).
Local Notation K := (member (row_at cells)).
Local Notation L := (latch (row_at cells)).
Lemma full p w : 0 < w -> K p w -> G w (ref p) (word st (id p)).
Proof.
  intros W P. exact (good_tap _ _ H _ (Tap (id p) w None (pg p) (ix p)) W (conj P eq_refl)).
Qed.
Lemma fragment p w o n : 0 < n -> 0 <= o -> o+n <= w -> w < 2^32 ->
  K p w -> G n (slice p w o n) (grab st p o n).
Proof.
  intros N O B W P. apply (good_tap _ _ H n (read_field p w o) N).
  exact (conj P (conj O (conj B W))).
Qed.
Lemma flagbit p : K p 1 -> PhysicalGuard.read d st (id p) (flag_of st p).
Proof. intro P. exact (tap_bit _ _ H _ _ _ P). Qed.
Lemma held q t j o w : 0 < w -> L q t j o w ->
  G w (ref (old q j)) (current st q j).
Proof.
  intros W [J [P _]]. unfold current. rewrite <- J. now apply full.
Qed.
Lemma update_reg q t j o w x :
  0 < w -> 0 <= o -> o+w <= 106 ->
  L q t j o w -> K (update t) 106 -> word st (id (update t)) = x ->
  current after q j = cut x o w.
Proof.
  intros W O B [J [_ A]] T X.
  destruct (fragment _ _ _ _ W O B ltac:(lia) T) as [N E].
  pose proof (resize_same d st _ _ _ W N E) as R.
  pose proof (U _ _ _ A eq_refl eq_refl _ R) as V.
  cbn [RV.lhs] in V. unfold current,word. rewrite <- J,V. unfold grab. now rewrite X.
Qed.
Lemma packed_value q : 0 <= q < 64 ->
  let t := port_at q in word st (id (update t)) = packed_d st q t.
Proof.
  intros B t. destruct (StqUpdate.valid _ B)
    as (Al & Fr & Va & Tg & D & Dx & A & Ax & P & Px & E0 & E1 & E2 & E3 & E4 & T & Ud & Up & Uf).
  fold t in Al,Fr,Va,Tg,D,Dx,A,Ax,P,Px,E0,E1,E2,E3,E4,T,Ud,Up,Uf.
  assert (G0 : G 32 (ref (stale t)) (if flag_of st (sta t) then 0 else current st q 12)).
  { refine (mux _ _ H _ _ _ _ _ _ _ _ _ _ E0 ltac:(lia) (flagbit _ A) _ (held _ _ _ _ 32 ltac:(lia) Up)).
    split;[lia|reflexivity]. }
  assert (G1 : G 32 (ref (physical t)) (pa_d st q t)).
  { refine (mux _ _ H _ _ _ _ _ _ _ _ _ _ E1 ltac:(lia) (flagbit _ P) _ G0).
    apply fragment;try lia;exact Px. }
  assert (G2 : G 32 (ref (newdata t)) (data_d st q t)).
  { refine (mux _ _ H _ _ _ _ _ _ _ _ _ _ E2 ltac:(lia) (flagbit _ D) _ (held _ _ _ _ 32 ltac:(lia) Ud)).
    apply fragment;try lia;exact Dx. }
  assert (G3 : G 3 (ref (newfunc t)) (func_d st q t)).
  { refine (mux _ _ H _ _ _ _ _ _ _ _ _ _ E3 ltac:(lia) (flagbit _ A) _ (held _ _ _ _ 3 ltac:(lia) Uf)).
    apply fragment;try lia;exact Ax. }
  apply (result _ _ H _ _ _ _ E4).
  enough (Z : G 106 (ref (update t)) (packed_d st q t)) by exact (proj2 Z).
  unfold packed_d,next.
  refine (mux _ _ H _ _ _ _ _ _ _ _ _ _ E4 ltac:(lia) (flagbit _ Al) _ _).
  - apply (LoadAddress.combine _ _ 96 10);try lia.
    + split;[lia|reflexivity].
    + apply (LoadAddress.combine _ _ 3 7);try lia.
      * apply fragment;try lia;exact Fr.
      * split;[lia|reflexivity].
  - apply (LoadAddress.combine _ _ 32 74);try lia.
    + now apply full;try lia.
    + apply (LoadAddress.combine _ _ 64 10);try lia.
      * apply (LoadAddress.combine _ _ 32 32);try lia;assumption.
      * apply (LoadAddress.combine _ _ 3 7);try lia;[exact G3|now apply full;try lia].
Qed.
End Path.
End StqWrite.
