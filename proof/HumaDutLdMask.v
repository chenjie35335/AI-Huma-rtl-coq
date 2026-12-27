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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutLdEnable HumaDutPriority.
Import LdEnable.
From Huma Require Import HumaDutLdTrace HumaDutCommit HumaDutCsrEvent HumaDutLoadHistory
  HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadAddress HumaDutNpcFetch.
Import LoadLogic.
From Huma Require Import HumaDutReadTree HumaDutReadRoute HumaDutReadZero.
From Huma Require Import HumaDutLdClass.
Module LdMask.
Section Circuit.
Variables d st : State.
Hypothesis H : observed d st.
Hypothesis L : LdClass.memory st.
Local Notation B := (PhysicalGuard.read d st).
(* Any of the five RV32 loads suppresses the default illegal-instruction bit. *)
Lemma decoded : LoadDecode.load st = true -> B 215828 false.
Proof.
  clear L. intro L.
  pose proof (tap_bit _ _ H 215768 268 528 ltac:(vm_compute;auto)) as X215768.
  pose proof (decode_eq _ _ H 209231 198 109 3 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209231.
  pose proof (gate_drop _ _ H 215783 269 645 209231 215768 _ _ ltac:(vm_compute;reflexivity) X209231 X215768) as X215783.
  pose proof (decode_eq _ _ H 209216 198 108 4099 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209216.
  pose proof (gate_drop _ _ H 215793 270 478 209216 215783 _ _ ltac:(vm_compute;reflexivity) X209216 X215783) as X215793.
  pose proof (decode_eq _ _ H 209215 198 107 8195 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209215.
  pose proof (gate_drop _ _ H 215805 277 143 209215 215793 _ _ ltac:(vm_compute;reflexivity) X209215 X215793) as X215805.
  pose proof (decode_eq _ _ H 209204 198 106 16387 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209204.
  pose proof (gate_drop _ _ H 215813 278 705 209204 215805 _ _ ltac:(vm_compute;reflexivity) X209204 X215805) as X215813.
  pose proof (decode_eq _ _ H 209193 198 105 20483 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209193.
  pose proof (gate_drop _ _ H 215828 279 562 209193 215813 _ _ ltac:(vm_compute;reflexivity) X209193 X215813) as X215828.
  revert X215828. unfold LoadDecode.load in L.
  destruct (hit st 20483), (hit st 16387), (hit st 8195), (hit st 4099), (hit st 3);
    try discriminate; exact (fun x => x).
Qed.
Lemma masked k p n a b pa na :
  row_at cells p n = Some (eqn k (VExprCond (node a) (RV.lit 1 0) (node b))) ->
  located pa na a 1 -> B b false -> B k false.
Proof.
  intros T A X. pose proof (gate_drop _ _ H _ _ _ _ _ _ _ T (tap_bit _ _ H _ _ _ A) X) as E.
  now rewrite andb_false_r in E.
Qed.
Lemma memory_decoded : B 215864 false.
Proof.
  destruct L as [K|S].
  - pose proof (decoded K) as X215828.
  pose proof (masked 215838 286 89 209190 215828 198 104 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X215828) as X215838.
  pose proof (masked 215848 287 149 209176 215838 198 103 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X215838) as X215848.
  pose proof (masked 215864 288 249 209169 215848 198 102 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X215848) as X215864.
    exact X215864.
  - pose proof (tap_bit _ _ H 215828 279 562 ltac:(vm_compute;auto)) as X215828.
    pose proof (decode_eq _ _ H 209190 198 104 35 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209190.
    pose proof (gate_drop _ _ H 215838 286 89 209190 215828 _ _ ltac:(vm_compute;reflexivity) X209190 X215828) as X215838.
    pose proof (decode_eq _ _ H 209176 198 103 4131 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209176.
    pose proof (gate_drop _ _ H 215848 287 149 209176 215838 _ _ ltac:(vm_compute;reflexivity) X209176 X215838) as X215848.
    pose proof (decode_eq _ _ H 209169 198 102 8227 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209169.
    pose proof (gate_drop _ _ H 215864 288 249 209169 215848 _ _ ltac:(vm_compute;reflexivity) X209169 X215848) as X215864.
    revert X215864. unfold LoadDecode.store in S.
    destruct (hit st 8227), (hit st 4131), (hit st 35);
      try discriminate; exact (fun x => x).
Qed.
Lemma legal : B 216342 false.
Proof.
  pose proof memory_decoded as X215864.
  pose proof (masked 215874 295 255 209729 215864 198 151 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X215864) as X215874.
  pose proof (masked 215885 296 574 209726 215874 198 150 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X215874) as X215885.
  pose proof (masked 215893 298 1106 209719 215885 198 149 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X215885) as X215893.
  pose proof (masked 215908 302 882 209703 215893 198 148 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X215893) as X215908.
  pose proof (masked 215918 306 553 209702 215908 198 147 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X215908) as X215918.
  pose proof (masked 215928 309 323 209693 215918 198 146 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X215918) as X215928.
  pose proof (masked 215943 318 428 209680 215928 198 145 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X215928) as X215943.
  pose proof (masked 215953 323 274 209679 215943 198 144 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X215943) as X215953.
  pose proof (masked 215964 325 539 209667 215953 198 143 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X215953) as X215964.
  pose proof (masked 215972 330 103 209656 215964 198 142 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X215964) as X215972.
  pose proof (masked 215987 335 173 209655 215972 198 141 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X215972) as X215987.
  pose proof (masked 215997 339 655 209642 215987 198 140 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X215987) as X215997.
  pose proof (masked 216007 343 491 209633 215997 198 139 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X215997) as X216007.
  pose proof (masked 216022 346 535 209631 216007 198 138 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X216007) as X216022.
  pose proof (masked 216033 348 595 209617 216022 198 137 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X216022) as X216033.
  pose proof (masked 216044 352 413 209610 216033 198 136 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X216033) as X216044.
  pose proof (masked 216052 355 552 209608 216044 198 135 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X216044) as X216052.
  pose proof (masked 216067 356 373 209593 216052 198 134 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X216052) as X216067.
  pose proof (masked 216077 357 385 209587 216067 198 133 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X216067) as X216077.
  pose proof (masked 216088 358 375 209585 216077 198 132 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X216077) as X216088.
  pose proof (masked 216103 359 137 209569 216088 198 131 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X216088) as X216103.
  pose proof (masked 216113 360 136 209564 216103 198 130 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X216103) as X216113.
  pose proof (masked 216124 360 568 209562 216113 198 129 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X216113) as X216124.
  pose proof (masked 216132 365 169 209545 216124 198 128 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X216124) as X216132.
  pose proof (masked 216147 378 69 209540 216132 198 127 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X216132) as X216147.
  pose proof (masked 216157 380 254 209537 216147 198 126 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X216147) as X216157.
  pose proof (masked 216167 381 629 209522 216157 198 125 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X216157) as X216167.
  pose proof (masked 216182 383 797 209517 216167 198 124 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X216167) as X216182.
  pose proof (masked 216192 384 1211 209511 216182 198 123 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X216182) as X216192.
  pose proof (masked 216203 387 236 209496 216192 198 122 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X216192) as X216203.
  pose proof (masked 216211 389 119 209487 216203 198 121 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X216203) as X216211.
  pose proof (masked 216226 391 714 209472 216211 198 120 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X216211) as X216226.
  pose proof (masked 216236 393 132 209471 216226 198 119 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X216226) as X216236.
  pose proof (masked 216246 399 228 209462 216236 198 118 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X216236) as X216246.
  pose proof (masked 216262 403 367 209449 216246 198 117 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X216246) as X216262.
  pose proof (masked 216272 406 657 209438 216262 198 116 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X216262) as X216272.
  pose proof (masked 216283 413 6 209427 216272 198 115 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X216272) as X216283.
  pose proof (masked 216291 415 859 209426 216283 198 114 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X216283) as X216291.
  pose proof (masked 216306 417 193 209413 216291 198 113 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X216291) as X216306.
  pose proof (masked 216317 419 84 209404 216306 198 112 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X216306) as X216317.
  pose proof (masked 216327 424 9 209402 216317 198 111 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X216317) as X216327.
  pose proof (masked 216342 427 710 209387 216327 198 110 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X216327) as X216342.
  exact X216342.
Qed.
End Circuit.
End LdMask.
