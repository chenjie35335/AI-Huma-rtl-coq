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
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPc.
From Huma Require Import HumaDutTrapLogic HumaDutIrqTarget HumaDutTrapPriority HumaDutWbBase.

From Huma Require Import HumaDutCauseGate.
Module CauseRows.
Import CauseMux.
Local Opaque term combine.

Definition machine x :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (term 3 x 0)
    (term 7 x 1))
    (term 11 x 2))
    (term 8 x 3))
    (term 9 x 4))
    (term 12 x 5))
    (term 13 x 6))
    (term 15 x 7))
    (term 2 x 8))
    (term 3 x 9)).
Lemma machine_row d st : observed d st ->
  word st 57075 = machine (word st 57055).
Proof.
  intro H.
  pose proof (item d st H 57056 439 (Tap 57055 10 (Some 0) 325 165) 3 57055
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat constructor;discriminate) eq_refl 0 eq_refl) as A0.
  pose proof (item d st H 57057 440 (Tap 57055 10 (Some 1) 325 165) 7 57055
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat constructor;discriminate) eq_refl 1 eq_refl) as A1.
  pose proof (merge d st H 57058 334 10 57056 57057 _ _ ltac:(vm_compute;reflexivity) A0 A1) as B1.
  pose proof (item d st H 57059 441 (Tap 57055 10 (Some 2) 325 165) 11 57055
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat constructor;discriminate) eq_refl 2 eq_refl) as A2.
  pose proof (merge d st H 57060 339 168 57058 57059 _ _ ltac:(vm_compute;reflexivity) B1 A2) as B2.
  pose proof (item d st H 57061 442 (Tap 57055 10 (Some 3) 325 165) 8 57055
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat constructor;discriminate) eq_refl 3 eq_refl) as A3.
  pose proof (merge d st H 57062 343 18 57060 57061 _ _ ltac:(vm_compute;reflexivity) B2 A3) as B3.
  pose proof (item d st H 57063 443 (Tap 57055 10 (Some 4) 325 165) 9 57055
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat constructor;discriminate) eq_refl 4 eq_refl) as A4.
  pose proof (merge d st H 57064 346 70 57062 57063 _ _ ltac:(vm_compute;reflexivity) B3 A4) as B4.
  pose proof (item d st H 57065 444 (Tap 57055 10 (Some 5) 325 165) 12 57055
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat constructor;discriminate) eq_refl 5 eq_refl) as A5.
  pose proof (merge d st H 57067 348 245 57064 57065 _ _ ltac:(vm_compute;reflexivity) B4 A5) as B5.
  pose proof (item d st H 57068 445 (Tap 57055 10 (Some 6) 325 165) 13 57055
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat constructor;discriminate) eq_refl 6 eq_refl) as A6.
  pose proof (merge d st H 57069 352 203 57067 57068 _ _ ltac:(vm_compute;reflexivity) B5 A6) as B6.
  pose proof (item d st H 57070 446 (Tap 57055 10 (Some 7) 325 165) 15 57055
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat constructor;discriminate) eq_refl 7 eq_refl) as A7.
  pose proof (merge d st H 57071 355 280 57069 57070 _ _ ltac:(vm_compute;reflexivity) B6 A7) as B7.
  pose proof (item d st H 57072 447 (Tap 57055 10 (Some 8) 325 165) 2 57055
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat constructor;discriminate) eq_refl 8 eq_refl) as A8.
  pose proof (merge d st H 57073 356 168 57071 57072 _ _ ltac:(vm_compute;reflexivity) B7 A8) as B8.
  pose proof (item d st H 57074 448 (Tap 57055 10 (Some 9) 325 165) 3 57055
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat constructor;discriminate) eq_refl 9 eq_refl) as A9.
  pose proof (merge d st H 57075 357 310 57073 57074 _ _ ltac:(vm_compute;reflexivity) B8 A9) as B9.
  exact (CauseMux.result d st _ _ _ B9).
Qed.
Definition supervisor x :=
  (combine (combine (combine (combine (combine (combine (combine (combine (term 9 x 0)
    (term 5 x 1))
    (term 8 x 2))
    (term 1 x 3))
    (term 12 x 4))
    (term 13 x 5))
    (term 15 x 6))
    (term 2 x 7))
    (term 3 x 8)).
Lemma supervisor_row d st : observed d st ->
  word st 57096 = supervisor (word st 57078).
Proof.
  intro H.
  pose proof (item d st H 57079 430 (Tap 57078 9 (Some 0) 325 164) 9 57078
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat constructor;discriminate) eq_refl 0 eq_refl) as A0.
  pose proof (item d st H 57080 431 (Tap 57078 9 (Some 1) 325 164) 5 57078
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat constructor;discriminate) eq_refl 1 eq_refl) as A1.
  pose proof (merge d st H 57081 334 9 57079 57080 _ _ ltac:(vm_compute;reflexivity) A0 A1) as B1.
  pose proof (item d st H 57083 432 (Tap 57078 9 (Some 2) 325 164) 8 57078
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat constructor;discriminate) eq_refl 2 eq_refl) as A2.
  pose proof (merge d st H 57084 339 167 57081 57083 _ _ ltac:(vm_compute;reflexivity) B1 A2) as B2.
  pose proof (item d st H 57085 433 (Tap 57078 9 (Some 3) 325 164) 1 57078
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat constructor;discriminate) eq_refl 3 eq_refl) as A3.
  pose proof (merge d st H 57086 343 17 57084 57085 _ _ ltac:(vm_compute;reflexivity) B2 A3) as B3.
  pose proof (item d st H 57087 434 (Tap 57078 9 (Some 4) 325 164) 12 57078
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat constructor;discriminate) eq_refl 4 eq_refl) as A4.
  pose proof (merge d st H 57088 346 69 57086 57087 _ _ ltac:(vm_compute;reflexivity) B3 A4) as B4.
  pose proof (item d st H 57089 435 (Tap 57078 9 (Some 5) 325 164) 13 57078
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat constructor;discriminate) eq_refl 5 eq_refl) as A5.
  pose proof (merge d st H 57090 348 244 57088 57089 _ _ ltac:(vm_compute;reflexivity) B4 A5) as B5.
  pose proof (item d st H 57091 436 (Tap 57078 9 (Some 6) 325 164) 15 57078
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat constructor;discriminate) eq_refl 6 eq_refl) as A6.
  pose proof (merge d st H 57092 352 202 57090 57091 _ _ ltac:(vm_compute;reflexivity) B5 A6) as B6.
  pose proof (item d st H 57093 437 (Tap 57078 9 (Some 7) 325 164) 2 57078
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat constructor;discriminate) eq_refl 7 eq_refl) as A7.
  pose proof (merge d st H 57094 355 279 57092 57093 _ _ ltac:(vm_compute;reflexivity) B6 A7) as B7.
  pose proof (item d st H 57095 438 (Tap 57078 9 (Some 8) 325 164) 3 57078
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat constructor;discriminate) eq_refl 8 eq_refl) as A8.
  pose proof (merge d st H 57096 356 167 57094 57095 _ _ ltac:(vm_compute;reflexivity) B7 A8) as B8.
  exact (CauseMux.result d st _ _ _ B8).
Qed.
End CauseRows.
