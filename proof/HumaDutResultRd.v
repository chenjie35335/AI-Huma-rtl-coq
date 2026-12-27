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
From Huma Require Import HumaDutReadTree HumaDutReadZero HumaDutReadRoute HumaDutWbBase.
Import ReadZero ReadTree.
Module ResultRd.
Definition field := Tap 209152 32 (Some 7) 197 62.
Definition commands := [
  (L 209387 198 110, L 225294 393 133);
  (L 209402 198 111, L 225279 391 715);
  (L 209404 198 112, L 225263 389 120);
  (L 209413 198 113, L 225248 387 237);
  (L 209426 198 114, L 225236 384 1212);
  (L 209427 198 115, L 225221 383 798);
  (L 209438 198 116, L 225203 381 630);
  (L 209449 198 117, L 225189 380 255);
  (L 209462 198 118, L 225174 378 70);
  (L 209471 198 119, L 225156 365 170);
  (L 209472 198 120, L 225142 360 569);
  (L 209487 198 121, L 225126 360 137);
  (L 209496 198 122, L 225111 359 138);
  (L 209511 198 123, L 225095 358 376);
  (L 209517 198 124, L 225080 357 386);
  (L 209522 198 125, L 225068 356 374);
  (L 209537 198 126, L 225052 355 553);
  (L 209540 198 127, L 225034 352 414);
  (L 209545 198 128, L 225020 348 596);
  (L 209562 198 129, L 225005 346 536);
  (L 209564 198 130, L 224987 343 492);
  (L 209569 198 131, L 224973 339 656);
  (L 209585 198 132, L 224958 335 174);
  (L 209587 198 133, L 224943 330 104);
  (L 209593 198 134, L 224927 325 540);
  (L 209608 198 135, L 224912 323 275);
  (L 209610 198 136, L 224900 318 429);
  (L 209617 198 137, L 224885 309 324);
  (L 209631 198 138, L 224867 306 554);
  (L 209633 198 139, L 224853 302 883);
  (L 209642 198 140, L 224838 298 1107);
  (L 209655 198 141, L 224819 296 575);
  (L 209656 198 142, L 224816 295 256);
  (L 209667 198 143, L 224814 288 250);
  (L 209679 198 144, L 224806 287 150);
  (L 209680 198 145, L 224805 286 90);
  (L 209693 198 146, L 224803 279 563);
  (L 209702 198 147, L 224802 278 706);
  (L 209703 198 148, L 224801 277 144);
  (L 209719 198 149, L 224800 270 479);
  (L 209726 198 150, L 224786 269 646);
  (L 209729 198 151, L 224772 268 529);
  (L 209193 198 105, L 224762 268 155);
  (L 209204 198 106, L 224745 267 732);
  (L 209215 198 107, L 224731 266 191);
  (L 209216 198 108, L 224717 251 356);
  (L 209231 198 109, L 224703 250 410);
  (L 209793 198 158, L 224693 247 384);
  (L 211242 198 159, L 224676 246 119);
  (L 211821 198 160, L 224662 221 685);
  (L 211834 198 161, L 224648 217 165)].
Lemma table : chain (tap_expr 5 field) commands.
Proof. vm_compute;repeat constructor. Qed.
Definition supplied st := LoadDecode.accepted st && any st (tests commands).
Definition trapped st := flag st 208728 || flag st 99521.
Theorem decode start env snapshots k :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in PhysicalGuard.active st ->
  word st 225341 = (if supplied st then bitSlice (word st 209152) 7 12 else 0) /\
  DutTrace.signal st 100663 1 (Z.b2z (trapped st)).
Proof.
  intros L0 st [Act _]. destruct (at_edge _ _ _ _ L0) as [d H].
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as I.
  pose proof (tap_bit _ _ H 209125 191 81 ltac:(vm_compute;auto)) as F.
  assert (A : PhysicalGuard.read d st 104581 true) by
    exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) Act).
  split.
  - pose proof (ReadTree.select d st H commands _ _ table
      (good_tap _ _ H 5 field ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))) as D.
    assert (Z0 : good d st 5 (RV.lit 5 0) 0) by (split;[lia|reflexivity]).
    pose proof (mux d st H 225309 399 229 5 209125 (node 225294) (RV.lit 5 0) _ _ _
      ltac:(vm_compute;reflexivity) ltac:(lia) F D Z0) as B.
    pose proof (mux d st H 225323 403 368 5 104581 (node 225309) (RV.lit 5 0) _ _ _
      ltac:(vm_compute;reflexivity) ltac:(lia) A B Z0) as C.
    pose proof (mux d st H 225341 406 658 5 208728 (RV.lit 5 0) (node 225323) _ _ _
      ltac:(vm_compute;reflexivity) ltac:(lia) I Z0 C) as E.
    pose proof (WbBase.observed_pin _ _ _ _ _ (proj2 E)) as V.
    unfold supplied,LoadDecode.accepted. fold st in V. unfold word at 1. rewrite V.
    destruct (flag st 208728),(flag st 209125);reflexivity.
  - pose proof (gate_and d st H 99991 832 208 104581 99521 _ _ ltac:(vm_compute;reflexivity)
      A (tap_bit _ _ H 99521 831 429 ltac:(vm_compute;auto))) as S.
    exact (PhysicalGuard.field _ _ _ _ (gate_or d st H 100663 832 344 208728 99991 _ _
      ltac:(vm_compute;reflexivity) I S)).
Qed.
End ResultRd.
Print Assumptions ResultRd.decode.
