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

From Huma Require Import HumaDutExAluDispatch2 HumaDutStqFastTypeQBHeldReady
 HumaDutStqFastTypeQBHeldDecode HumaDutStqFastTypeQBHeldClass HumaDutStqFastTypeQBHeldDisjoint
 HumaDutStqFastTypeQBHeldBack HumaDutStqFastTypeQBHeldBusy.
From Huma Require Import HumaDutNpcBankCheck HumaDutResultCheck.
Module StqFastTypeQBHeldBlock2.

Import StqFastTypeQBHeldDecode StqFastTypeQBHeldClass StqFastTypeQBHeldDisjoint StqFastTypeQBHeldBack.Ops ExAluDispatch2.
Definition comparisons := [(ReadZero.L 16625 442 184);(ReadZero.L 16626 442 185);(ReadZero.L 16627 442 186);(ReadZero.L 16628 442 187);(ReadZero.L 16629 442 188);(ReadZero.L 16630 442 189);(ReadZero.L 16631 442 190);(ReadZero.L 16632 442 191);(ReadZero.L 16633 442 192);(ReadZero.L 16634 442 193);(ReadZero.L 16636 442 194);(ReadZero.L 16637 442 195);(ReadZero.L 16638 442 196);(ReadZero.L 16639 442 197);(ReadZero.L 16640 442 198);(ReadZero.L 16641 442 199);(ReadZero.L 16642 442 200)].
Local Definition page_mask:=Eval vm_compute in List.app (List.repeat false 442) [true].
Local Lemma table_ok : let f:=ResultCheck.cache page_mask in
 forallb (fun i=>NpcBankCheck.drive f (StqFastTypeQBHeldDecode.pin comparisons i) 1
   (StqFastTypeQBHeldDecode.compare port (Z.of_nat i))) (seq 0 17)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma checked : choices port comparisons.
Proof.
 intros j N. apply (NpcBankCheck.drive_ok page_mask).
 exact (proj1 (forallb_forall _ _) table_ok j ltac:(apply in_seq;lia)).
Qed.
Theorem no_issue d st : observed d st -> flag st 52840=true -> flag st 56756=true -> flag st 52849=false.
Proof.
 intros H A G. pose proof (StqFastTypeQBHeldBusy.blocked2 _ _ H A G) as B.
 pose proof (blocked _ _ H (ReadZero.L 52840 296 98) (ReadZero.L 53311 352 185) (ReadZero.L 52850 355 263) (ReadZero.L 52851 356 154) (ReadZero.L 53312 296 944) (ReadZero.L 53313 355 264)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B) as C.
 pose proof (conditional _ _ H (ReadZero.L 53314 356 155) (ReadZero.L 53313 355 264) 81794
  ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(lia)) as Z.
 rewrite C in Z.
 pose proof (conditional _ _ H (ReadZero.L 53310 378 27) (ReadZero.L 53309 365 120) 16384
  ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(lia)) as V.
 pose proof (either _ _ H (ReadZero.L 53310 378 27) (ReadZero.L 53314 356 155) (ReadZero.L 53389 380 149) _ _ ltac:(vm_compute;reflexivity) V Z) as O.
 pose proof (StqFastTypeQBHeldBack.Ops.gate _ _ H (ReadZero.L 53389 380 149) _ (ReadZero.L 53390 381 581) O ltac:(vm_compute;reflexivity)) as Q.
 destruct (flag st 52849) eqn:P;[|reflexivity].
 pose proof (proj1 (alu _ _ H port connection P)) as I.
 pose proof (StqFastTypeQBHeldReady.ready _ _ 2%nat H ltac:(lia) I) as R.
 pose proof (available _ _ (ReadZero.L 53390 381 581) _ _ (ReadZero.L 16643 445 906) (ReadZero.L 16644 448 223) _ H connection checked
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Q
    ltac:(destruct (flag st 89879),(flag st (id (ReadZero.L 53309 365 120)));vm_compute;auto) P) as E.
 change (flag st 16644=true) in R. change (flag st 16644=false) in E. congruence.
Qed.
End StqFastTypeQBHeldBlock2.
