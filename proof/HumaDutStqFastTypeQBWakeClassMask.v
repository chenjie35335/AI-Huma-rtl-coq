From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutSelect.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import ReadZero LoadLogic.

From Huma Require Import HumaDutStqFastTypeQBHeldDecode HumaDutStqFastTypeQBHeldBack.
From Huma Require Import HumaDutStqFastTypeQBWakeClass.
Module StqFastTypeQBWakeClassMask.
Import StqFastTypeQBWakeClass StqFastTypeQBHeldBack.Ops.
Lemma narrow d st l : observed d st -> (l<6)%nat ->
 exists n,Select.good d st 17 (op (allowed_ l)) n /\ possible n /\ (l<>O -> Z.land n (StqFastTypeQBHeldDecode.hot 6)=0).
Proof.
 intros H I. destruct l as [|[|[|[|[|[|l]]]]]];[| | | | | |lia].
- pose proof (conditional _ _ H (L 53291 378 22) (L 53290 365 112) 16384 ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(lia)) as H53291.
   pose proof (conditional _ _ H (L 53295 356 150) (L 53294 355 259) 81794 ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(lia)) as H53295.
   pose proof (either _ _ H (L 53291 378 22) (L 53295 356 150) (L 53383 380 146) _ _ ltac:(vm_compute;reflexivity) H53291 H53295) as H53383.
   pose proof (conditional _ _ H (L 53299 356 152) (L 53298 355 261) 64 ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(lia)) as H53299.
   pose proof (either _ _ H (L 53383 380 146) (L 53299 356 152) (L 53384 381 578) _ _ ltac:(vm_compute;reflexivity) H53383 H53299) as H53384.
   pose proof (StqFastTypeQBHeldBack.Ops.gate _ _ H (L 53384 381 578) _ (L 53385 383 745) H53384 ltac:(vm_compute;reflexivity)) as Q.
   eexists. split;[exact Q|]. destruct (flag st 89879),(flag st (id (L 53290 365 112))),(flag st (id (L 53294 355 259))),(flag st (id (L 53298 355 261)));split;intros;first [reflexivity|contradiction].
 - pose proof (conditional _ _ H (L 53303 355 267) (L 53302 352 188) 32768 ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(lia)) as H53303.
   pose proof (conditional _ _ H (L 53307 343 7) (L 53306 339 156) 81794 ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(lia)) as H53307.
   pose proof (either _ _ H (L 53303 355 267) (L 53307 343 7) (L 53387 356 157) _ _ ltac:(vm_compute;reflexivity) H53303 H53307) as H53387.
   pose proof (StqFastTypeQBHeldBack.Ops.gate _ _ H (L 53387 356 157) _ (L 53388 357 301) H53387 ltac:(vm_compute;reflexivity)) as Q.
   eexists. split;[exact Q|]. destruct (flag st 89879),(flag st (id (L 53302 352 188))),(flag st (id (L 53306 339 156)));split;intros;first [reflexivity|contradiction].
 - pose proof (conditional _ _ H (L 53310 378 27) (L 53309 365 120) 16384 ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(lia)) as H53310.
   pose proof (conditional _ _ H (L 53314 356 155) (L 53313 355 264) 81794 ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(lia)) as H53314.
   pose proof (either _ _ H (L 53310 378 27) (L 53314 356 155) (L 53389 380 149) _ _ ltac:(vm_compute;reflexivity) H53310 H53314) as H53389.
   pose proof (StqFastTypeQBHeldBack.Ops.gate _ _ H (L 53389 380 149) _ (L 53390 381 581) H53389 ltac:(vm_compute;reflexivity)) as Q.
   eexists. split;[exact Q|]. destruct (flag st 89879),(flag st (id (L 53309 365 120))),(flag st (id (L 53313 355 264)));split;intros;first [reflexivity|contradiction].
 - pose proof (conditional _ _ H (L 53317 355 269) (L 53316 352 190) 32768 ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(lia)) as H53317.
   pose proof (conditional _ _ H (L 53322 343 12) (L 53321 339 161) 81794 ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(lia)) as H53322.
   pose proof (either _ _ H (L 53317 355 269) (L 53322 343 12) (L 53391 356 158) _ _ ltac:(vm_compute;reflexivity) H53317 H53322) as H53391.
   pose proof (StqFastTypeQBHeldBack.Ops.gate _ _ H (L 53391 356 158) _ (L 53392 357 302) H53391 ltac:(vm_compute;reflexivity)) as Q.
   eexists. split;[exact Q|]. destruct (flag st 89879),(flag st (id (L 53316 352 190))),(flag st (id (L 53321 339 161)));split;intros;first [reflexivity|contradiction].
 - pose proof (conditional _ _ H (L 53326 320 77) (L 53325 312 154) 81794 ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(lia)) as H53326.
   pose proof (StqFastTypeQBHeldBack.Ops.gate _ _ H (L 53326 320 77) _ (L 53394 324 65) H53326 ltac:(vm_compute;reflexivity)) as Q.
   eexists. split;[exact Q|]. destruct (flag st 89879),(flag st (id (L 53325 312 154)));split;intros;first [reflexivity|contradiction].
 - pose proof (conditional _ _ H (L 53330 320 79) (L 53329 312 156) 81794 ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(lia)) as H53330.
   pose proof (StqFastTypeQBHeldBack.Ops.gate _ _ H (L 53330 320 79) _ (L 53395 324 66) H53330 ltac:(vm_compute;reflexivity)) as Q.
   eexists. split;[exact Q|]. destruct (flag st 89879),(flag st (id (L 53329 312 156)));split;intros;first [reflexivity|contradiction].
Qed.
Lemma mask d st l : observed d st -> (l<6)%nat ->
 exists n,Select.good d st 17 (op (allowed_ l)) n /\ possible n.
Proof.
 intros H I. destruct (narrow _ _ _ H I) as [n [G [P _]]]. exists n;auto.
Qed.
End StqFastTypeQBWakeClassMask.
