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

From Huma Require Import HumaDutExAluDispatch1 HumaDutStqFastTypeQBHeldReady
 HumaDutStqFastTypeQBHeldDecode HumaDutStqFastTypeQBHeldClass HumaDutStqFastTypeQBHeldDisjoint
 HumaDutStqFastTypeQBHeldBack HumaDutStqFastTypeQBHeldBusy.
From Huma Require Import HumaDutNpcBankCheck HumaDutResultCheck.
Module StqFastTypeQBHeldBlock1.

Import StqFastTypeQBHeldDecode StqFastTypeQBHeldClass StqFastTypeQBHeldDisjoint StqFastTypeQBHeldBack.Ops ExAluDispatch1.
Definition comparisons := [(ReadZero.L 16466 419 611);(ReadZero.L 16467 419 612);(ReadZero.L 16468 419 613);(ReadZero.L 16469 419 614);(ReadZero.L 16470 419 615);(ReadZero.L 16471 419 616);(ReadZero.L 16472 419 617);(ReadZero.L 16473 419 618);(ReadZero.L 16474 419 619);(ReadZero.L 16475 419 620);(ReadZero.L 16476 419 621);(ReadZero.L 16477 419 622);(ReadZero.L 16478 419 623);(ReadZero.L 16480 419 624);(ReadZero.L 16481 419 625);(ReadZero.L 16482 419 626);(ReadZero.L 16483 419 627)].
Local Definition page_mask:=Eval vm_compute in List.app (List.repeat false 419) [true].
Local Lemma table_ok : let f:=ResultCheck.cache page_mask in
 forallb (fun i=>NpcBankCheck.drive f (StqFastTypeQBHeldDecode.pin comparisons i) 1
   (StqFastTypeQBHeldDecode.compare port (Z.of_nat i))) (seq 0 17)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma checked : choices port comparisons.
Proof.
 intros j N. apply (NpcBankCheck.drive_ok page_mask).
 exact (proj1 (forallb_forall _ _) table_ok j ltac:(apply in_seq;lia)).
Qed.
Theorem no_issue d st : observed d st -> flag st 52804=true -> flag st 56811=true -> flag st 52813=false.
Proof.
 intros H A G. pose proof (StqFastTypeQBHeldBusy.blocked1 _ _ H A G) as B.
 pose proof (blocked _ _ H (ReadZero.L 52804 296 96) (ReadZero.L 53304 333 395) (ReadZero.L 52814 339 155) (ReadZero.L 52815 343 6) (ReadZero.L 53305 296 941) (ReadZero.L 53306 339 156)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B) as C.
 pose proof (conditional _ _ H (ReadZero.L 53307 343 7) (ReadZero.L 53306 339 156) 81794
  ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(lia)) as Z.
 rewrite C in Z.
 pose proof (conditional _ _ H (ReadZero.L 53303 355 267) (ReadZero.L 53302 352 188) 32768
  ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(lia)) as V.
 pose proof (either _ _ H (ReadZero.L 53303 355 267) (ReadZero.L 53307 343 7) (ReadZero.L 53387 356 157) _ _ ltac:(vm_compute;reflexivity) V Z) as O.
 pose proof (StqFastTypeQBHeldBack.Ops.gate _ _ H (ReadZero.L 53387 356 157) _ (ReadZero.L 53388 357 301) O ltac:(vm_compute;reflexivity)) as Q.
 destruct (flag st 52813) eqn:P;[|reflexivity].
 pose proof (proj1 (alu _ _ H port connection P)) as I.
 pose proof (StqFastTypeQBHeldReady.ready _ _ 1%nat H ltac:(lia) I) as R.
 pose proof (available _ _ (ReadZero.L 53388 357 301) _ _ (ReadZero.L 16484 425 126) (ReadZero.L 16485 428 109) _ H connection checked
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Q
    ltac:(destruct (flag st 89879),(flag st (id (ReadZero.L 53302 352 188)));vm_compute;auto) P) as E.
 change (flag st 16485=true) in R. change (flag st 16485=false) in E. congruence.
Qed.
End StqFastTypeQBHeldBlock1.
