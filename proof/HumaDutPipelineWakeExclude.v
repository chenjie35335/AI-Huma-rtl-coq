From Huma Require Import HumaDutPipelineWakeInput.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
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

From Huma Require Import HumaDutExAluDispatch1 HumaDutExAluDispatch3.

From Huma Require Import HumaDutStqFastTypeQBHeldUnit1 HumaDutStqFastTypeQBHeldUnit3.
From Huma Require Import HumaDutStqFastTypeQBHeldBack HumaDutStqFastTypeQBHeldReady
 HumaDutStqFastTypeQBHeldBlock1 HumaDutStqFastTypeQBHeldBlock3.
From Huma Require Import HumaDutPipelineWakeBlock.
Module PipelineWakeExclude.
Import PipelineWakeBlock.
Import StqFastTypeQBHeldBack.Ops PipelineWakeInput.
Section S1.
Import ExAluDispatch1 StqFastTypeQBHeldBlock1.
Theorem block1 d st : observed d st -> flag st 52794=true -> flag st 52792=false.
Proof.
 intros H B.
 pose proof (blocked _ _ H (ReadZero.L 52789 296 95) (ReadZero.L 56826 348 233) (ReadZero.L 52793 352 187) (ReadZero.L 52794 355 266) (ReadZero.L 53301 296 939) (ReadZero.L 53302 352 188)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B) as C.
 pose proof (conditional _ _ H (ReadZero.L 53307 343 7) (ReadZero.L 53306 339 156) 81794
  ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(lia)) as Z.
 pose proof (conditional _ _ H (ReadZero.L 53303 355 267) (ReadZero.L 53302 352 188) 32768
  ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(lia)) as V. rewrite C in V.
 pose proof (either _ _ H (ReadZero.L 53303 355 267) (ReadZero.L 53307 343 7) (ReadZero.L 53387 356 157) _ _ ltac:(vm_compute;reflexivity) V Z) as O.
 pose proof (StqFastTypeQBHeldBack.Ops.gate _ _ H (ReadZero.L 53387 356 157) _ (ReadZero.L 53388 357 301) O ltac:(vm_compute;reflexivity)) as Q.
 destruct (flag st 52792) eqn:P;[|reflexivity].
 destruct (fired _ _ _ H (proj1 StqFastTypeQBHeldUnit1.wired) ltac:(vm_compute;reflexivity) P) as [I [X Y]].
 pose proof (number _ X Y) as D.
 pose proof (StqFastTypeQBHeldReady.ready _ _ 1%nat H ltac:(lia) I) as R.
 pose proof (available _ _ (ReadZero.L 53388 357 301) _ _ (ReadZero.L 16484 425 126) (ReadZero.L 16485 428 109) _ H connection checked
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Q
    ltac:(destruct (flag st 89879),(flag st (id (ReadZero.L 53306 339 156)));vm_compute;auto) D) as E.
 change (flag st 16485=true) in R. change (flag st 16485=false) in E. congruence.
Qed.
End S1.
Section S3.
Import ExAluDispatch3 StqFastTypeQBHeldBlock3.
Theorem block3 d st : observed d st -> flag st 52866=true -> flag st 52864=false.
Proof.
 intros H B.
 pose proof (blocked _ _ H (ReadZero.L 52861 296 99) (ReadZero.L 56906 348 236) (ReadZero.L 52865 352 189) (ReadZero.L 52866 355 268) (ReadZero.L 53315 296 945) (ReadZero.L 53316 352 190)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B) as C.
 pose proof (conditional _ _ H (ReadZero.L 53322 343 12) (ReadZero.L 53321 339 161) 81794
  ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(lia)) as Z.
 pose proof (conditional _ _ H (ReadZero.L 53317 355 269) (ReadZero.L 53316 352 190) 32768
  ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(lia)) as V. rewrite C in V.
 pose proof (either _ _ H (ReadZero.L 53317 355 269) (ReadZero.L 53322 343 12) (ReadZero.L 53391 356 158) _ _ ltac:(vm_compute;reflexivity) V Z) as O.
 pose proof (StqFastTypeQBHeldBack.Ops.gate _ _ H (ReadZero.L 53391 356 158) _ (ReadZero.L 53392 357 302) O ltac:(vm_compute;reflexivity)) as Q.
 destruct (flag st 52864) eqn:P;[|reflexivity].
 destruct (fired _ _ _ H (proj1 StqFastTypeQBHeldUnit3.wired) ltac:(vm_compute;reflexivity) P) as [I [X Y]].
 pose proof (number _ X Y) as D.
 pose proof (StqFastTypeQBHeldReady.ready _ _ 3%nat H ltac:(lia) I) as R.
 pose proof (available _ _ (ReadZero.L 53392 357 302) _ _ (ReadZero.L 16800 457 956) (ReadZero.L 16801 461 204) _ H connection checked
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Q
    ltac:(destruct (flag st 89879),(flag st (id (ReadZero.L 53321 339 161)));vm_compute;auto) D) as E.
 change (flag st 16801=true) in R. change (flag st 16801=false) in E. congruence.
Qed.
End S3.
End PipelineWakeExclude.
