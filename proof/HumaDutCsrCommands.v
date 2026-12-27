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
From Huma Require Import HumaDutLoadCore HumaDutLoadAddress HumaDutLoadDecode
  HumaDutCsr HumaDutCsrAbsent.
Import LoadLogic.
Module CsrCommands.
(* The reference has no external pre-state input for these ten fields.
   Evaluate its six Zicsr write paths on an address hit. The command
   qualifiers and data operands precede all per-field muxes. *)
Definition take st code := hit st code && flag st 223308.
Definition writes st := take st 4211 && flag st 96088.
Definition modifies st code := take st code && flag st 90726 && flag st 98697.
Definition writes_i st := take st 20595 && negb (flag st 223394).
Definition clears_i st := take st 28787 && flag st 90726 && negb (flag st 223326).
Definition command st :=
  if clears_i st then word st 72602 else
  if modifies st 24691 then word st 72652 else
  if writes_i st then word st 210259 else
  if modifies st 12403 then word st 72736 else
  if modifies st 8307 then word st 72787 else
  if writes st then word st 215200 else 0.
Definition effect st := if LoadDecode.accepted st then command st else 0.
Definition quiet st := writes st = false /\ modifies st 8307 = false /\
  modifies st 12403 = false /\ writes_i st = false /\ modifies st 24691 = false /\
  clears_i st = false.
Lemma quiet_effect st : quiet st -> effect st = 0.
Proof.
  intros (A & B & C & D & E & F). unfold effect,command.
  rewrite A,B,C,D,E,F. destruct (LoadDecode.accepted st);reflexivity.
Qed.
Lemma denied st : flag st 223308 = false -> quiet st.
Proof.
  intro A. unfold quiet,writes,modifies,writes_i,clears_i,take.
  rewrite A,!andb_false_r. repeat split.
Qed.
Lemma other st :
  ~ In (decode st mod 2^32) [4211;8307;12403;20595;24691;28787] -> quiet st.
Proof.
  intro N. unfold quiet,writes,modifies,writes_i,clears_i,take,hit.
  remember (decode st mod 2^32) as v. cbn [In] in N.
  repeat match goal with |- context [Z.eqb ?c v] =>
    destruct (Z.eqb_spec c v); [exfalso;tauto|]
  end. repeat split.
Qed.

Section Paths.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation G := (good d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma address_select p n k a :
  row_at cells p n = Some (Bank.post k 1 (test (node 216475) (RV.lit 12 a))) ->
  DutTrace.signal st 216475 12 a -> B k true.
Proof.
  intros T S. pose proof (read_at _ _ H 216475 12 486 294 a ltac:(vm_compute;auto) S) as X.
  apply (compute _ _ H _ _ _ _ _ _ T). unfold ev,test,node,RV.resize,RV.cast.
  cbn [evalExpr sfbits]. unfold rd in X. rewrite X.
  change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((a mod 2^12) =? (a mod 2^12))))) = value 1 1).
  now rewrite Z.eqb_refl.
Qed.
Lemma immediate : G 32 Bank.immediate (word st 210259).
Proof.
  pose proof (good_tap _ _ H 5 (Tap 210259 5 None 427%nat 708%nat)
    ltac:(lia) ltac:(vm_compute;auto)) as U.
  assert (V : G 27 (RV.lit 27 0) 0) by (split;[lia|reflexivity]).
  pose proof (LoadAddress.combine _ _ 27 5 _ _ _ _ ltac:(lia) ltac:(lia) V U) as J.
  unfold parts in J. rewrite Zmod_0_l,Z.shiftl_0_l,Z.lor_0_l,(Z.mod_small _ _ (proj1 U)) in J by lia.
  exact J.
Qed.
Lemma mux32 p n k a b c x y z :
  row_at cells p n = Some (Bank.mux k a b c) ->
  B a x -> G 32 b y -> G 32 c z -> G 32 (node k) (if x then y else z).
Proof. intros T. exact (mux _ _ H _ _ _ _ _ _ _ _ _ _ T ltac:(lia)). Qed.
Lemma combine2 (x y z : bool) (a b : Z) :
  (if x then if y then if z then a else b else b else b) =
  (if x && z && y then a else b).
Proof. destruct x,y,z;reflexivity. Qed.
Lemma combine3 (x y z u : bool) (a b : Z) :
  (if x then if y then if z then if u then a else b else b else b else b) =
  (if x && u && z && y then a else b).
Proof. destruct x,y,z,u;reflexivity. Qed.
Lemma alternate2 (x y z : bool) (a b : Z) :
  (if x then if y then b else if z then a else b else b) =
  (if x && z && negb y then a else b).
Proof. destruct x,y,z;reflexivity. Qed.
Lemma alternate3 (x y z u : bool) (a b : Z) :
  (if x then if y then b else if z then if u then a else b else b else b) =
  (if x && u && z && negb y then a else b).
Proof. destruct x,y,z,u;reflexivity. Qed.
Lemma run off a ids :
  PhysicalGuard.active st ->
  Absent.cone off a ids -> DutTrace.signal st 216475 12 a ->
  G 32 (node (nth 31 ids 0)) (effect st).
Proof.
  unfold Absent.cone. cbn zeta.
  intros [Act _] (R0 & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19 & R20 & R21 & R22 & R23 & R24 & R25 & R26 & R27 & R28 & R29 & R30 & R31) S.
  pose proof (address_select _ _ _ _ R0 S) as Sel.
  assert (Z0 : G 32 Bank.zero 0) by (split;[lia|reflexivity]).
  assert (X104581 : B 104581 true) by
    exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) Act).
  pose proof (tap_bit _ _ H 90726 431 456 ltac:(vm_compute;auto)) as X90726.
  pose proof (tap_bit _ _ H 96088 819 719 ltac:(vm_compute;auto)) as X96088.
  pose proof (tap_bit _ _ H 98697 819 718 ltac:(vm_compute;auto)) as X98697.
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as X208728.
  pose proof (tap_bit _ _ H 209125 191 81 ltac:(vm_compute;auto)) as X209125.
  pose proof (tap_bit _ _ H 223308 819 265 ltac:(vm_compute;auto)) as X223308.
  pose proof (tap_bit _ _ H 223326 819 567 ltac:(vm_compute;auto)) as X223326.
  pose proof (tap_bit _ _ H 223394 819 568 ltac:(vm_compute;auto)) as X223394.
  pose proof (decode_eq _ _ H 209402 198 111 28787 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209402.
  pose proof (decode_eq _ _ H 209404 198 112 24691 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209404.
  pose proof (decode_eq _ _ H 209413 198 113 20595 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209413.
  pose proof (decode_eq _ _ H 209426 198 114 12403 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209426.
  pose proof (decode_eq _ _ H 209427 198 115 8307 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209427.
  pose proof (decode_eq _ _ H 209438 198 116 4211 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209438.
  assert (W215200 : G 32 (node 215200) (word st 215200)) by
    exact (good_tap _ _ H 32 (Tap 215200 32 None 826%nat 228%nat) ltac:(lia) ltac:(vm_compute;auto)).
  assert (W72787 : G 32 (node 72787) (word st 72787)) by
    exact (good_tap _ _ H 32 (Tap 72787 32 None 826%nat 312%nat) ltac:(lia) ltac:(vm_compute;auto)).
  assert (W72736 : G 32 (node 72736) (word st 72736)) by
    exact (good_tap _ _ H 32 (Tap 72736 32 None 826%nat 441%nat) ltac:(lia) ltac:(vm_compute;auto)).
  assert (W72602 : G 32 (node 72602) (word st 72602)) by
    exact (good_tap _ _ H 32 (Tap 72602 32 None 820%nat 346%nat) ltac:(lia) ltac:(vm_compute;auto)).
  assert (W72652 : G 32 (node 72652) (word st 72652)) by
    exact (good_tap _ _ H 32 (Tap 72652 32 None 820%nat 347%nat) ltac:(lia) ltac:(vm_compute;auto)).
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R1 Sel W215200 Z0) as L1.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R2 X223308 L1 Z0) as L2.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R3 X96088 L2 Z0) as L3.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R4 X209438 L3 Z0) as L4.
  rewrite combine2 in L4.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R5 Sel W72787 L4) as L5.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R6 X223308 L5 L4) as L6.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R7 X90726 L6 L4) as L7.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R8 X98697 L7 L4) as L8.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R9 X209427 L8 L4) as L9.
  rewrite combine3 in L9.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R10 Sel W72736 L9) as L10.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R11 X223308 L10 L9) as L11.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R12 X90726 L11 L9) as L12.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R13 X98697 L12 L9) as L13.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R14 X209426 L13 L9) as L14.
  rewrite combine3 in L14.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R15 Sel immediate L14) as L15.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R16 X223308 L15 L14) as L16.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R17 X223394 L14 L16) as L17.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R18 X209413 L17 L14) as L18.
  rewrite alternate2 in L18.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R19 Sel W72652 L18) as L19.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R20 X223308 L19 L18) as L20.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R21 X90726 L20 L18) as L21.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R22 X98697 L21 L18) as L22.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R23 X209404 L22 L18) as L23.
  rewrite combine3 in L23.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R24 Sel W72602 L23) as L24.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R25 X223308 L24 L23) as L25.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R26 X90726 L25 L23) as L26.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R27 X223326 L23 L26) as L27.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R28 X209402 L27 L23) as L28.
  rewrite alternate3 in L28.
  change (G 32 (node (nth 28 ids 0)) (command st)) in L28.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R29 X209125 L28 Z0) as L29.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R30 X104581 L29 Z0) as L30.
  pose proof (mux32 _ _ _ _ _ _ _ _ _ R31 X208728 Z0 L30) as L31.
  revert L31. unfold effect,LoadDecode.accepted.
  destruct (flag st 208728), (flag st 209125);exact (fun P => P).
Qed.
End Paths.
End CsrCommands.
