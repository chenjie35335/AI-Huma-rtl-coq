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

From Huma Require Import HumaDutExAluDispatch3 HumaDutStqFastTypeQBHeldReady
 HumaDutStqFastTypeQBHeldDecode HumaDutStqFastTypeQBHeldClass HumaDutStqFastTypeQBHeldDisjoint
 HumaDutStqFastTypeQBHeldBack HumaDutStqFastTypeQBHeldBusy.
From Huma Require Import HumaDutNpcBankCheck HumaDutResultCheck.
Module StqFastTypeQBHeldBlock3.

Import StqFastTypeQBHeldDecode StqFastTypeQBHeldClass StqFastTypeQBHeldDisjoint StqFastTypeQBHeldBack.Ops ExAluDispatch3.
Definition comparisons := [(ReadZero.L 16782 456 249);(ReadZero.L 16783 456 250);(ReadZero.L 16784 456 251);(ReadZero.L 16785 456 252);(ReadZero.L 16786 456 253);(ReadZero.L 16787 456 254);(ReadZero.L 16788 456 255);(ReadZero.L 16790 456 256);(ReadZero.L 16791 456 257);(ReadZero.L 16792 456 258);(ReadZero.L 16793 456 259);(ReadZero.L 16794 456 260);(ReadZero.L 16795 456 261);(ReadZero.L 16796 456 262);(ReadZero.L 16797 456 263);(ReadZero.L 16798 456 264);(ReadZero.L 16799 456 265)].
Local Definition page_mask:=Eval vm_compute in List.app (List.repeat false 456) [true].
Local Lemma table_ok : let f:=ResultCheck.cache page_mask in
 forallb (fun i=>NpcBankCheck.drive f (StqFastTypeQBHeldDecode.pin comparisons i) 1
   (StqFastTypeQBHeldDecode.compare port (Z.of_nat i))) (seq 0 17)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma checked : choices port comparisons.
Proof.
 intros j N. apply (NpcBankCheck.drive_ok page_mask).
 exact (proj1 (forallb_forall _ _) table_ok j ltac:(apply in_seq;lia)).
Qed.
Theorem no_issue d st : observed d st -> flag st 52877=true -> flag st 56890=true -> flag st 52886=false.
Proof.
 intros H A G. pose proof (StqFastTypeQBHeldBusy.blocked3 _ _ H A G) as B.
 pose proof (blocked _ _ H (ReadZero.L 52877 296 100) (ReadZero.L 53319 334 1) (ReadZero.L 52887 339 160) (ReadZero.L 52888 343 11) (ReadZero.L 53320 296 947) (ReadZero.L 53321 339 161)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B) as C.
 pose proof (conditional _ _ H (ReadZero.L 53322 343 12) (ReadZero.L 53321 339 161) 81794
  ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(lia)) as Z.
 rewrite C in Z.
 pose proof (conditional _ _ H (ReadZero.L 53317 355 269) (ReadZero.L 53316 352 190) 32768
  ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(lia)) as V.
 pose proof (either _ _ H (ReadZero.L 53317 355 269) (ReadZero.L 53322 343 12) (ReadZero.L 53391 356 158) _ _ ltac:(vm_compute;reflexivity) V Z) as O.
 pose proof (StqFastTypeQBHeldBack.Ops.gate _ _ H (ReadZero.L 53391 356 158) _ (ReadZero.L 53392 357 302) O ltac:(vm_compute;reflexivity)) as Q.
 destruct (flag st 52886) eqn:P;[|reflexivity].
 pose proof (proj1 (alu _ _ H port connection P)) as I.
 pose proof (StqFastTypeQBHeldReady.ready _ _ 3%nat H ltac:(lia) I) as R.
 pose proof (available _ _ (ReadZero.L 53392 357 302) _ _ (ReadZero.L 16800 457 956) (ReadZero.L 16801 461 204) _ H connection checked
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Q
    ltac:(destruct (flag st 89879),(flag st (id (ReadZero.L 53316 352 190)));vm_compute;auto) P) as E.
 change (flag st 16801=true) in R. change (flag st 16801=false) in E. congruence.
Qed.
End StqFastTypeQBHeldBlock3.
