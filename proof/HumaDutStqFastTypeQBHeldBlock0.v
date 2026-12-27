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

From Huma Require Import HumaDutExAluDispatch0 HumaDutStqFastTypeQBHeldReady
 HumaDutStqFastTypeQBHeldDecode HumaDutStqFastTypeQBHeldClass HumaDutStqFastTypeQBHeldDisjoint
 HumaDutStqFastTypeQBHeldBack HumaDutStqFastTypeQBHeldBusy.
From Huma Require Import HumaDutNpcBankCheck HumaDutResultCheck.
Module StqFastTypeQBHeldBlock0.

Import StqFastTypeQBHeldDecode StqFastTypeQBHeldClass StqFastTypeQBHeldDisjoint StqFastTypeQBHeldBack.Ops ExAluDispatch0.
Definition comparisons := [(ReadZero.L 16307 402 245);(ReadZero.L 16308 402 246);(ReadZero.L 16309 402 247);(ReadZero.L 16310 402 248);(ReadZero.L 16311 402 249);(ReadZero.L 16312 402 250);(ReadZero.L 16313 402 251);(ReadZero.L 16314 402 252);(ReadZero.L 16315 402 253);(ReadZero.L 16316 402 254);(ReadZero.L 16317 402 255);(ReadZero.L 16318 402 256);(ReadZero.L 16319 402 257);(ReadZero.L 16320 402 258);(ReadZero.L 16321 402 259);(ReadZero.L 16322 402 260);(ReadZero.L 16324 402 261)].
Local Definition page_mask:=Eval vm_compute in List.app (List.repeat false 402) [true].
Local Lemma table_ok : let f:=ResultCheck.cache page_mask in
 forallb (fun i=>NpcBankCheck.drive f (StqFastTypeQBHeldDecode.pin comparisons i) 1
   (StqFastTypeQBHeldDecode.compare port (Z.of_nat i))) (seq 0 17)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma checked : choices port comparisons.
Proof.
 intros j N. apply (NpcBankCheck.drive_ok page_mask).
 exact (proj1 (forallb_forall _ _) table_ok j ltac:(apply in_seq;lia)).
Qed.
Theorem no_issue d st : observed d st -> flag st 52753=true -> flag st 56672=true -> flag st 52756=false.
Proof.
 intros H A G. pose proof (StqFastTypeQBHeldBusy.blocked0 _ _ H A G) as B.
 pose proof (blocked _ _ H (ReadZero.L 52753 296 93) (ReadZero.L 53292 352 181) (ReadZero.L 52757 355 258) (ReadZero.L 52758 356 149) (ReadZero.L 53293 296 933) (ReadZero.L 53294 355 259)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B) as C.
 pose proof (conditional _ _ H (ReadZero.L 53295 356 150) (ReadZero.L 53294 355 259) 81794
  ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(lia)) as Z.
 rewrite C in Z.
 pose proof (conditional _ _ H (ReadZero.L 53291 378 22) (ReadZero.L 53290 365 112) 16384
  ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(lia)) as V.
 pose proof (either _ _ H (ReadZero.L 53291 378 22) (ReadZero.L 53295 356 150) (ReadZero.L 53383 380 146) _ _ ltac:(vm_compute;reflexivity) V Z) as O.
 pose proof (conditional _ _ H (ReadZero.L 53299 356 152) (ReadZero.L 53298 355 261) 64
  ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(lia)) as Y.
 pose proof (either _ _ H (ReadZero.L 53383 380 146) (ReadZero.L 53299 356 152) (ReadZero.L 53384 381 578) _ _ ltac:(vm_compute;reflexivity) O Y) as D.
 pose proof (StqFastTypeQBHeldBack.Ops.gate _ _ H (ReadZero.L 53384 381 578) _ (ReadZero.L 53385 383 745) D ltac:(vm_compute;reflexivity)) as Q.
 destruct (flag st 52756) eqn:P;[|reflexivity].
 pose proof (proj1 (alu _ _ H port connection P)) as I.
 pose proof (StqFastTypeQBHeldReady.ready _ _ 0%nat H ltac:(lia) I) as R.
 pose proof (available _ _ (ReadZero.L 53385 383 745) _ _ (ReadZero.L 16325 405 26) (ReadZero.L 16326 407 364) _ H connection checked
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Q
    ltac:(destruct (flag st 89879),(flag st (id (ReadZero.L 53290 365 112))),(flag st (id (ReadZero.L 53298 355 261)));vm_compute;auto) P) as E.
 change (flag st 16326=true) in R. change (flag st 16326=false) in E. congruence.
Qed.
End StqFastTypeQBHeldBlock0.
