From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSelect HumaDutPc.
Import Frame Bus PhysicalPc.

From Huma Require Import HumaDutLoadCore.

Import LoadLogic.

From Huma Require Import HumaDutReadZero.

From Huma Require Import HumaDutMatchFtqLogic.
From Huma Require Import HumaDutStqFastTypeQBDRename.
Module StqFastTypeQBDMux.
Import StqFastTypeQBDRename.
Import Select ReadZero.
Definition floating i:=L (256326+29*Z.of_nat i) 863 (244+29*i).
Definition links:=[
 [L 182965 271 14;L 177754 269 704;L 177547 0 475;L 177689 130 85;L 204901 269 23];
 [L 182984 513 217;L 178415 511 144;L 178291 107 161;L 178372 509 105;L 204999 269 24];
 [L 182992 517 325;L 179033 513 220;L 178894 107 240;L 178968 511 147;L 205097 269 25];
 [L 183025 519 147;L 179699 517 328;L 179578 107 274;L 179662 513 223;L 205197 269 26];
 [L 183045 521 268;L 180417 519 150;L 180289 107 305;L 180370 517 331;L 205302 269 27];
 [L 183075 523 190;L 181156 521 271;L 181026 107 333;L 181106 519 153;L 205407 269 28];
 [L 183101 524 353;L 181904 523 193;L 181787 107 358;L 181870 521 274;L 205510 269 29];
 [L 183117 525 270;L 182701 524 356;L 182571 107 380;L 182653 523 196;L 205611 269 30]].
Definition pin i j:=nth j (nth i links []) (L 0 0 0).
Definition hit st i:=flag st (id (pin i 2)).
Definition bypass st i:=word st (id (pin i 3)).
Definition prior st i:=word st (id (pin i 4)).
Definition old st i:=if hit st i then bypass st i else prior st i.
Lemma wires i:(i<8)%nat ->
 let f:=pin i in id (f 0%nat)=id (input_tap i) /\
 drives (f 0%nat) 7 (VExprCond (op (floating i)) (RV.lit 7 0) (op (f 1%nat))) /\
 drives (f 1%nat) 7 (VExprCond (op (f 2%nat)) (op (f 3%nat)) (op (f 4%nat))) /\
 atwidth (f 2%nat) 1 /\ atwidth (f 3%nat) 7 /\ atwidth (f 4%nat) 7 /\ atwidth (floating i) 1.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor|]);lia. Qed.
Lemma mux d st i:observed d st -> (i<8)%nat -> StqFastTypeQBDRename.selected st i=if flag st (id (floating i)) then 0 else old st i.
Proof.
 intros H I. destruct (wires _ I) as (E&A&B&C&D&F&G).
 pose proof (LoadLogic.mux _ _ H _ _ _ 7 _ _ _ _ _ _ B ltac:(lia) (tap_bit _ _ H _ _ _ C)
  (PhysicalPc.get _ _ H _ _ _ _ D) (PhysicalPc.get _ _ H _ _ _ _ F)) as K.
 assert (O:good d st 7 (RV.lit 7 0) 0) by (split;[lia|reflexivity]).
 pose proof (LoadLogic.mux _ _ H _ _ _ 7 _ _ _ _ _ _ A ltac:(lia)
  (tap_bit _ _ H _ _ _ G) O K) as Z.

 unfold StqFastTypeQBDRename.selected. rewrite <- E. exact (MatchFtqBus.same _ _ _ _ _ Z).
Qed.
End StqFastTypeQBDMux.
