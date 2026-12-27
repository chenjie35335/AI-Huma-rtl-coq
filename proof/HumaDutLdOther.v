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
From Huma Require Import HumaDutLdMask.
Module LdOther.
Section Circuit.
Variables d st : State.
Hypothesis H : observed d st.
Hypothesis L : LdClass.memory st.
Local Notation B := (PhysicalGuard.read d st).
Lemma system : B 224016 false.
Proof.
  pose proof (tap_bit _ _ H 73420 94 948 ltac:(vm_compute;auto)) as X73420.
  pose proof (LdClass.full_miss _ _ H L 209487 198 121 270532723 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(intros [B1|B1];discriminate)) as X209487.
  pose proof (gate_and _ _ H 223514 217 146 209487 73420 _ _ ltac:(vm_compute;reflexivity) X209487 X73420) as X223514.
  change (B 223514 false) in X223514.
  pose proof (LdClass.full_miss _ _ H L 209472 198 120 807403635 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(intros [B1|B1];discriminate)) as X209472.
  pose proof (tap_bit _ _ H 223532 221 666 ltac:(vm_compute;auto)) as X223532.
  pose proof (ReadRoute.logic_mux _ _ H 223544 246 100 209472 223532 223514 _ _ _ ltac:(vm_compute;reflexivity) X209472 X223532 X223514) as X223544.
  change (B 223544 false) in X223544.
  pose proof (LdClass.full_miss _ _ H L 209471 198 119 2065694835 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(intros [B1|B1];discriminate)) as X209471.
  pose proof (gate_or _ _ H 223583 247 366 209471 223544 _ _ ltac:(vm_compute;reflexivity) X209471 X223544) as X223583.
  change (B 223583 false) in X223583.
  pose proof (LdClass.full_miss _ _ H L 209462 198 118 273678451 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(intros [B1|B1];discriminate)) as X209462.
  pose proof (tap_bit _ _ H 223569 250 397 ltac:(vm_compute;auto)) as X223569.
  pose proof (ReadRoute.logic_mux _ _ H 223587 251 344 209462 223569 223583 _ _ _ ltac:(vm_compute;reflexivity) X209462 X223569 X223583) as X223587.
  change (B 223587 false) in X223587.
  pose proof (LdClass.sfence_miss _ _ H L) as X209449.
  pose proof (tap_bit _ _ H 223601 266 179 ltac:(vm_compute;auto)) as X223601.
  pose proof (ReadRoute.logic_mux _ _ H 223614 267 721 209449 223601 223587 _ _ _ ltac:(vm_compute;reflexivity) X209449 X223601 X223587) as X223614.
  change (B 223614 false) in X223614.
  pose proof (LdClass.code_miss _ _ H L 209438 198 116 4211 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(intros [B1|B1];discriminate)) as X209438.
  pose proof (tap_bit _ _ H 223648 820 47 ltac:(vm_compute;auto)) as X223648.
  pose proof (ReadRoute.logic_mux _ _ H 223662 820 198 209438 223648 223614 _ _ _ ltac:(vm_compute;reflexivity) X209438 X223648 X223614) as X223662.
  change (B 223662 false) in X223662.
  pose proof (LdClass.code_miss _ _ H L 209427 198 115 8307 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(intros [B1|B1];discriminate)) as X209427.
  pose proof (tap_bit _ _ H 223711 821 63 ltac:(vm_compute;auto)) as X223711.
  pose proof (ReadRoute.logic_mux _ _ H 223725 821 148 209427 223711 223662 _ _ _ ltac:(vm_compute;reflexivity) X209427 X223711 X223662) as X223725.
  change (B 223725 false) in X223725.
  pose proof (LdClass.code_miss _ _ H L 209426 198 114 12403 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(intros [B1|B1];discriminate)) as X209426.
  pose proof (tap_bit _ _ H 223787 821 498 ltac:(vm_compute;auto)) as X223787.
  pose proof (ReadRoute.logic_mux _ _ H 223805 821 608 209426 223787 223725 _ _ _ ltac:(vm_compute;reflexivity) X209426 X223787 X223725) as X223805.
  change (B 223805 false) in X223805.
  pose proof (LdClass.code_miss _ _ H L 209413 198 113 20595 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(intros [B1|B1];discriminate)) as X209413.
  pose proof (tap_bit _ _ H 223850 821 939 ltac:(vm_compute;auto)) as X223850.
  pose proof (ReadRoute.logic_mux _ _ H 223863 822 37 209413 223850 223805 _ _ _ ltac:(vm_compute;reflexivity) X209413 X223850 X223805) as X223863.
  change (B 223863 false) in X223863.
  pose proof (LdClass.code_miss _ _ H L 209404 198 112 24691 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(intros [B1|B1];discriminate)) as X209404.
  pose proof (tap_bit _ _ H 223919 823 22 ltac:(vm_compute;auto)) as X223919.
  pose proof (ReadRoute.logic_mux _ _ H 223932 823 198 209404 223919 223863 _ _ _ ltac:(vm_compute;reflexivity) X209404 X223919 X223863) as X223932.
  change (B 223932 false) in X223932.
  pose proof (LdClass.code_miss _ _ H L 209402 198 111 28787 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(intros [B1|B1];discriminate)) as X209402.
  pose proof (tap_bit _ _ H 224000 823 902 ltac:(vm_compute;auto)) as X224000.
  pose proof (ReadRoute.logic_mux _ _ H 224016 824 15 209402 224000 223932 _ _ _ ltac:(vm_compute;reflexivity) X209402 X224000 X223932) as X224016.
  change (B 224016 false) in X224016.
  exact X224016.
Qed.
Lemma branch : B 215609 false.
Proof.
  pose proof (tap_bit _ _ H 215370 481 924 ltac:(vm_compute;auto)) as X215370.
  pose proof (LdClass.jal _ _ H L) as X211242.
  pose proof (gate_and _ _ H 215385 483 66 211242 215370 _ _ ltac:(vm_compute;reflexivity) X211242 X215370) as X215385.
  change (B 215385 false) in X215385.
  pose proof (LdClass.code_miss _ _ H L 209793 198 158 103 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(intros [B1|B1];discriminate)) as X209793.
  pose proof (tap_bit _ _ H 215395 827 41 ltac:(vm_compute;auto)) as X215395.
  pose proof (ReadRoute.logic_mux _ _ H 215406 827 185 209793 215395 215385 _ _ _ ltac:(vm_compute;reflexivity) X209793 X215395 X215385) as X215406.
  change (B 215406 false) in X215406.
  pose proof (LdClass.code_miss _ _ H L 209777 198 157 99 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(intros [B1|B1];discriminate)) as X209777.
  pose proof (tap_bit _ _ H 215429 827 464 ltac:(vm_compute;auto)) as X215429.
  pose proof (ReadRoute.logic_mux _ _ H 215439 827 569 209777 215429 215406 _ _ _ ltac:(vm_compute;reflexivity) X209777 X215429 X215406) as X215439.
  change (B 215439 false) in X215439.
  pose proof (LdClass.code_miss _ _ H L 209772 198 156 4195 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(intros [B1|B1];discriminate)) as X209772.
  pose proof (tap_bit _ _ H 215464 827 776 ltac:(vm_compute;auto)) as X215464.
  pose proof (ReadRoute.logic_mux _ _ H 215474 827 879 209772 215464 215439 _ _ _ ltac:(vm_compute;reflexivity) X209772 X215464 X215439) as X215474.
  change (B 215474 false) in X215474.
  pose proof (LdClass.code_miss _ _ H L 209769 198 155 16483 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(intros [B1|B1];discriminate)) as X209769.
  pose proof (tap_bit _ _ H 215493 828 46 ltac:(vm_compute;auto)) as X215493.
  pose proof (ReadRoute.logic_mux _ _ H 215508 828 150 209769 215493 215474 _ _ _ ltac:(vm_compute;reflexivity) X209769 X215493 X215474) as X215508.
  change (B 215508 false) in X215508.
  pose proof (LdClass.code_miss _ _ H L 209754 198 154 20579 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(intros [B1|B1];discriminate)) as X209754.
  pose proof (tap_bit _ _ H 215529 828 357 ltac:(vm_compute;auto)) as X215529.
  pose proof (ReadRoute.logic_mux _ _ H 215544 828 462 209754 215529 215508 _ _ _ ltac:(vm_compute;reflexivity) X209754 X215529 X215508) as X215544.
  change (B 215544 false) in X215544.
  pose proof (LdClass.code_miss _ _ H L 209749 198 153 24675 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(intros [B1|B1];discriminate)) as X209749.
  pose proof (tap_bit _ _ H 215565 828 681 ltac:(vm_compute;auto)) as X215565.
  pose proof (ReadRoute.logic_mux _ _ H 215574 828 792 209749 215565 215544 _ _ _ ltac:(vm_compute;reflexivity) X209749 X215565 X215544) as X215574.
  change (B 215574 false) in X215574.
  pose proof (LdClass.code_miss _ _ H L 209744 198 152 28771 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(intros [B1|B1];discriminate)) as X209744.
  pose proof (tap_bit _ _ H 215599 829 310 ltac:(vm_compute;auto)) as X215599.
  pose proof (ReadRoute.logic_mux _ _ H 215609 829 884 209744 215599 215574 _ _ _ ltac:(vm_compute;reflexivity) X209744 X215599 X215574) as X215609.
  change (B 215609 false) in X215609.
  exact X215609.
Qed.
Lemma excluded : B 224069 false /\ B 215646 false /\
  B 214139 false /\ B 214080 false /\ B 214000 false /\ B 224209 false.
Proof.
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as X208728.
  pose proof (tap_bit _ _ H 104581 105 113 ltac:(vm_compute;auto)) as X104581.
  pose proof (tap_bit _ _ H 209125 191 81 ltac:(vm_compute;auto)) as X209125.
  pose proof (tap_bit _ _ H 214023 11 70 ltac:(vm_compute;auto)) as X214023.
  pose proof (tap_bit _ _ H 214034 42 286 ltac:(vm_compute;auto)) as X214034.
  pose proof (tap_bit _ _ H 213953 94 949 ltac:(vm_compute;auto)) as X213953.
  pose proof (LdClass.full_miss _ _ H L 209569 198 131 115 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(intros [B1|B1];discriminate)) as X209569.
  pose proof (LdClass.full_miss _ _ H L 209564 198 130 1048691 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(intros [B1|B1];discriminate)) as X209564.
  pose proof (LdMask.legal _ _ H L) as X216342.
  pose proof (system) as X224016.
  pose proof (branch) as X215609.
  pose proof (gate_and _ _ H 216352 431 490 209125 216342 _ _ ltac:(vm_compute;reflexivity) X209125 X216342) as X216352.
  try rewrite andb_false_r in X216352. change (B 216352 false) in X216352.
  pose proof (gate_and _ _ H 216363 433 654 104581 216352 _ _ ltac:(vm_compute;reflexivity) X104581 X216352) as X216363.
  try rewrite andb_false_r in X216363. change (B 216363 false) in X216363.
  pose proof (gate_drop _ _ H 216371 436 942 208728 216363 _ _ ltac:(vm_compute;reflexivity) X208728 X216363) as X216371.
  try rewrite andb_false_r in X216371. change (B 216371 false) in X216371.
  pose proof (gate_and _ _ H 224027 824 160 209125 224016 _ _ ltac:(vm_compute;reflexivity) X209125 X224016) as X224027.
  try rewrite andb_false_r in X224027. change (B 224027 false) in X224027.
  pose proof (gate_or _ _ H 224041 824 305 216371 224027 _ _ ltac:(vm_compute;reflexivity) X216371 X224027) as X224041.
  try rewrite andb_false_r in X224041. change (B 224041 false) in X224041.
  pose proof (gate_and _ _ H 224056 824 450 104581 224041 _ _ ltac:(vm_compute;reflexivity) X104581 X224041) as X224056.
  try rewrite andb_false_r in X224056. change (B 224056 false) in X224056.
  pose proof (gate_drop _ _ H 224069 824 595 208728 224056 _ _ ltac:(vm_compute;reflexivity) X208728 X224056) as X224069.
  try rewrite andb_false_r in X224069. change (B 224069 false) in X224069.
  pose proof (gate_and _ _ H 215624 830 393 209125 215609 _ _ ltac:(vm_compute;reflexivity) X209125 X215609) as X215624.
  try rewrite andb_false_r in X215624. change (B 215624 false) in X215624.
  pose proof (gate_and _ _ H 215635 830 873 104581 215624 _ _ ltac:(vm_compute;reflexivity) X104581 X215624) as X215635.
  try rewrite andb_false_r in X215635. change (B 215635 false) in X215635.
  pose proof (gate_drop _ _ H 215646 831 154 208728 215635 _ _ ltac:(vm_compute;reflexivity) X208728 X215635) as X215646.
  try rewrite andb_false_r in X215646. change (B 215646 false) in X215646.
  pose proof (gate_and _ _ H 214103 217 150 209569 214023 _ _ ltac:(vm_compute;reflexivity) X209569 X214023) as X214103.
  try rewrite andb_false_r in X214103. change (B 214103 false) in X214103.
  pose proof (gate_and _ _ H 214113 221 670 209125 214103 _ _ ltac:(vm_compute;reflexivity) X209125 X214103) as X214113.
  try rewrite andb_false_r in X214113. change (B 214113 false) in X214113.
  pose proof (gate_and _ _ H 214123 246 104 104581 214113 _ _ ltac:(vm_compute;reflexivity) X104581 X214113) as X214123.
  try rewrite andb_false_r in X214123. change (B 214123 false) in X214123.
  pose proof (gate_drop _ _ H 214139 247 369 208728 214123 _ _ ltac:(vm_compute;reflexivity) X208728 X214123) as X214139.
  try rewrite andb_false_r in X214139. change (B 214139 false) in X214139.
  pose proof (gate_and _ _ H 214044 217 149 209569 214034 _ _ ltac:(vm_compute;reflexivity) X209569 X214034) as X214044.
  try rewrite andb_false_r in X214044. change (B 214044 false) in X214044.
  pose proof (gate_and _ _ H 214059 221 669 209125 214044 _ _ ltac:(vm_compute;reflexivity) X209125 X214044) as X214059.
  try rewrite andb_false_r in X214059. change (B 214059 false) in X214059.
  pose proof (gate_and _ _ H 214069 246 103 104581 214059 _ _ ltac:(vm_compute;reflexivity) X104581 X214059) as X214069.
  try rewrite andb_false_r in X214069. change (B 214069 false) in X214069.
  pose proof (gate_drop _ _ H 214080 247 368 208728 214069 _ _ ltac:(vm_compute;reflexivity) X208728 X214069) as X214080.
  try rewrite andb_false_r in X214080. change (B 214080 false) in X214080.
  pose proof (gate_and _ _ H 213964 217 148 209569 213953 _ _ ltac:(vm_compute;reflexivity) X209569 X213953) as X213964.
  try rewrite andb_false_r in X213964. change (B 213964 false) in X213964.
  pose proof (gate_and _ _ H 213979 221 668 209125 213964 _ _ ltac:(vm_compute;reflexivity) X209125 X213964) as X213979.
  try rewrite andb_false_r in X213979. change (B 213979 false) in X213979.
  pose proof (gate_and _ _ H 213989 246 102 104581 213979 _ _ ltac:(vm_compute;reflexivity) X104581 X213979) as X213989.
  try rewrite andb_false_r in X213989. change (B 213989 false) in X213989.
  pose proof (gate_drop _ _ H 214000 247 367 208728 213989 _ _ ltac:(vm_compute;reflexivity) X208728 X213989) as X214000.
  try rewrite andb_false_r in X214000. change (B 214000 false) in X214000.
  pose proof (gate_and _ _ H 224181 217 147 209125 209564 _ _ ltac:(vm_compute;reflexivity) X209125 X209564) as X224181.
  try rewrite andb_false_r in X224181. change (B 224181 false) in X224181.
  pose proof (gate_and _ _ H 224197 221 667 104581 224181 _ _ ltac:(vm_compute;reflexivity) X104581 X224181) as X224197.
  try rewrite andb_false_r in X224197. change (B 224197 false) in X224197.
  pose proof (gate_drop _ _ H 224209 246 101 208728 224197 _ _ ltac:(vm_compute;reflexivity) X208728 X224197) as X224209.
  try rewrite andb_false_r in X224209. change (B 224209 false) in X224209.
  repeat split;assumption.
Qed.
End Circuit.
End LdOther.
