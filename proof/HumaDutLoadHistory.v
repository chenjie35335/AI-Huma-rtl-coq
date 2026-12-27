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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode HumaDutLoadAddress
  HumaDutLoadFetch HumaDutLoadTrace.
From Huma Require HumaStoreChecker.
Import LoadLogic LoadDecode LoadAddress LoadFetch.
Module LoadHistory.
Definition opcode x := bitSlice x 0 7.
Definition funct3 x := bitSlice x 12 15.
Definition key x := Z.lor (Z.shiftl (funct3 x) 12) (opcode x).
Definition loads op :=
  (20483 =? op) || ((16387 =? op) || ((8195 =? op) || ((4099 =? op) || (3 =? op)))).
Definition bits op :=
  if 20483 =? op then 16 else if 16387 =? op then 8 else if 8195 =? op then 32
  else if 4099 =? op then 16 else if 3 =? op then 8 else 0.
Definition fire st i := accepted st && loads (key (raw st i)) && negb (fault st).
Definition history_ok st i :=
  LoadTrace.history st i 232192 = Z.b2z (fire st i) /\
  (fire st i = true ->
    LoadTrace.history st i 232190 = address st /\
    LoadTrace.history st i 232193 = bits (key (raw st i))).

Lemma canonical st : decode st mod 2^32 = key (word st 209152).
Proof.
  unfold decode,key,funct3,opcode,parts.
  set (x := word st 209152).
  pose proof (bitSlice_bounds 12 15 x) as A. pose proof (bitSlice_bounds 0 7 x) as B.
  change (0 <= bitSlice x 12 15 < 2^3) in A. change (0 <= bitSlice x 0 7 < 2^7) in B.
  rewrite !Zmod_0_l,!Z.shiftl_0_l,!Z.lor_0_l by lia.
  rewrite (Z.mod_small _ _ A), (Z.mod_small _ _ B).
  rewrite (Z.mod_small (bitSlice x 12 15) (2^20) ltac:(lia)),
    (Z.mod_small (bitSlice x 0 7) (2^12) ltac:(lia)).
  apply Z.mod_small. apply (HumaStoreChecker.bitwise_bounded Z.lor orb _ _ _ Z.lor_spec eq_refl).
  - lia.
  - rewrite Z.shiftl_mul_pow2 by lia. lia.
  - lia.
Qed.
Lemma fetch_contract start env snapshots k :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in let i := Slots.slot (env k) in
  PhysicalGuard.active st ->
  (LoadTrace.contract st i <-> history_ok st i).
Proof.
  intros L st i Act. pose proof (fetch _ _ _ _ L Act) as F. fold st i in F.
  unfold LoadTrace.contract, LoadTrace.data_history, history_ok, enabled, fire, load,
    size,hit,loads,bits. rewrite canonical,F.
  destruct (accepted st); [reflexivity|].
  cbn [andb]. split; intros [X _]; split; [exact X|discriminate|exact X|discriminate].
Qed.
Theorem trace start env snapshots k :
  DutTrace.legal start env snapshots k ->
  (PhysicalGuard.active (fst (snapshots k)) ->
    history_ok (fst (snapshots k)) (Slots.slot (env k))) ->
  forall j, In j [17;19;20]%nat -> LoadTrace.passes (fst (snapshots k)) j.
Proof.
  intros L C. apply (LoadTrace.trace _ _ _ _ L).
  intro A. exact (proj2 (fetch_contract _ _ _ _ L A) (C A)).
Qed.
End LoadHistory.
Print Assumptions LoadHistory.trace.
