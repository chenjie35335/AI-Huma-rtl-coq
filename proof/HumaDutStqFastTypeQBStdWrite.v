From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import Bus ReadZero.

From Huma Require Import HumaDutWbRobMask.

Import WbRobMask.
From Huma Require Import HumaDutStqFastTypeQBStdTree HumaDutStqFastTypeQBStdBus.
Import StqFastTypeQBStdTree.
Module B165 := StqFastTypeQBStdBus.
From Huma Require Import HumaDutStqFastTypeQBStdSlots.
Import StqFastTypeQBStdSlots.
Module StqFastTypeQBStdWrite.
Definition ports i:=nth i [
 (Merge (ReadZero.L 31544 752 327) (Merge (ReadZero.L 31542 745 59) (Merge (ReadZero.L 31540 743 1061) (Mask (ReadZero.L 31538 725 7) 0 (Tap 31513 16 (Some 0) 524 529))
 (Mask (ReadZero.L 31539 726 10) 1 (Tap 31519 16 (Some 0) 539 852)))
 (Mask (ReadZero.L 31541 727 13) 2 (Tap 31526 16 (Some 0) 573 409)))
 (Mask (ReadZero.L 31543 728 16) 3 (Tap 31532 16 (Some 0) 619 335)));
 (Merge (ReadZero.L 31602 752 328) (Merge (ReadZero.L 31600 745 60) (Merge (ReadZero.L 31598 743 1062) (Mask (ReadZero.L 31596 725 8) 0 (Tap 31513 16 (Some 1) 524 529))
 (Mask (ReadZero.L 31597 726 11) 1 (Tap 31519 16 (Some 1) 539 852)))
 (Mask (ReadZero.L 31599 727 14) 2 (Tap 31526 16 (Some 1) 573 409)))
 (Mask (ReadZero.L 31601 728 17) 3 (Tap 31532 16 (Some 1) 619 335)));
 (Merge (ReadZero.L 31661 752 329) (Merge (ReadZero.L 31659 745 61) (Merge (ReadZero.L 31657 743 1063) (Mask (ReadZero.L 31654 725 9) 0 (Tap 31513 16 (Some 2) 524 529))
 (Mask (ReadZero.L 31656 726 12) 1 (Tap 31519 16 (Some 2) 539 852)))
 (Mask (ReadZero.L 31658 727 15) 2 (Tap 31526 16 (Some 2) 573 409)))
 (Mask (ReadZero.L 31660 728 18) 3 (Tap 31532 16 (Some 2) 619 335)));
 (Merge (ReadZero.L 31720 752 330) (Merge (ReadZero.L 31718 745 62) (Merge (ReadZero.L 31716 743 1064) (Mask (ReadZero.L 31713 725 10) 0 (Tap 31513 16 (Some 3) 524 529))
 (Mask (ReadZero.L 31715 726 13) 1 (Tap 31519 16 (Some 3) 539 852)))
 (Mask (ReadZero.L 31717 727 16) 2 (Tap 31526 16 (Some 3) 573 409)))
 (Mask (ReadZero.L 31719 729 0) 3 (Tap 31532 16 (Some 3) 619 335)));
 (Merge (ReadZero.L 31778 752 331) (Merge (ReadZero.L 31776 745 63) (Merge (ReadZero.L 31774 743 1065) (Mask (ReadZero.L 31771 725 11) 0 (Tap 31513 16 (Some 4) 524 529))
 (Mask (ReadZero.L 31772 726 14) 1 (Tap 31519 16 (Some 4) 539 852)))
 (Mask (ReadZero.L 31775 727 17) 2 (Tap 31526 16 (Some 4) 573 409)))
 (Mask (ReadZero.L 31777 729 1) 3 (Tap 31532 16 (Some 4) 619 335)));
 (Merge (ReadZero.L 31836 752 332) (Merge (ReadZero.L 31834 745 64) (Merge (ReadZero.L 31831 743 1066) (Mask (ReadZero.L 31829 725 12) 0 (Tap 31513 16 (Some 5) 524 529))
 (Mask (ReadZero.L 31830 726 15) 1 (Tap 31519 16 (Some 5) 539 852)))
 (Mask (ReadZero.L 31833 727 18) 2 (Tap 31526 16 (Some 5) 573 409)))
 (Mask (ReadZero.L 31835 729 2) 3 (Tap 31532 16 (Some 5) 619 335)));
 (Merge (ReadZero.L 31894 752 333) (Merge (ReadZero.L 31892 745 65) (Merge (ReadZero.L 31889 743 1067) (Mask (ReadZero.L 31887 725 13) 0 (Tap 31513 16 (Some 6) 524 529))
 (Mask (ReadZero.L 31888 726 16) 1 (Tap 31519 16 (Some 6) 539 852)))
 (Mask (ReadZero.L 31890 728 0) 2 (Tap 31526 16 (Some 6) 573 409)))
 (Mask (ReadZero.L 31893 729 3) 3 (Tap 31532 16 (Some 6) 619 335)));
 (Merge (ReadZero.L 31952 752 334) (Merge (ReadZero.L 31949 745 66) (Merge (ReadZero.L 31947 743 1068) (Mask (ReadZero.L 31945 725 14) 0 (Tap 31513 16 (Some 7) 524 529))
 (Mask (ReadZero.L 31946 726 17) 1 (Tap 31519 16 (Some 7) 539 852)))
 (Mask (ReadZero.L 31948 728 1) 2 (Tap 31526 16 (Some 7) 573 409)))
 (Mask (ReadZero.L 31951 729 4) 3 (Tap 31532 16 (Some 7) 619 335)));
 (Merge (ReadZero.L 32009 752 335) (Merge (ReadZero.L 32006 745 67) (Merge (ReadZero.L 32004 743 1069) (Mask (ReadZero.L 32002 725 15) 0 (Tap 31513 16 (Some 8) 524 529))
 (Mask (ReadZero.L 32003 726 18) 1 (Tap 31519 16 (Some 8) 539 852)))
 (Mask (ReadZero.L 32005 728 2) 2 (Tap 31526 16 (Some 8) 573 409)))
 (Mask (ReadZero.L 32007 729 5) 3 (Tap 31532 16 (Some 8) 619 335)));
 (Merge (ReadZero.L 32065 752 336) (Merge (ReadZero.L 32063 745 68) (Merge (ReadZero.L 32061 743 1070) (Mask (ReadZero.L 32059 725 16) 0 (Tap 31513 16 (Some 9) 524 529))
 (Mask (ReadZero.L 32060 727 0) 1 (Tap 31519 16 (Some 9) 539 852)))
 (Mask (ReadZero.L 32062 728 3) 2 (Tap 31526 16 (Some 9) 573 409)))
 (Mask (ReadZero.L 32064 729 6) 3 (Tap 31532 16 (Some 9) 619 335)));
 (Merge (ReadZero.L 32122 752 337) (Merge (ReadZero.L 32120 745 69) (Merge (ReadZero.L 32118 743 1071) (Mask (ReadZero.L 32116 725 17) 0 (Tap 31513 16 (Some 10) 524 529))
 (Mask (ReadZero.L 32117 727 1) 1 (Tap 31519 16 (Some 10) 539 852)))
 (Mask (ReadZero.L 32119 728 4) 2 (Tap 31526 16 (Some 10) 573 409)))
 (Mask (ReadZero.L 32121 729 7) 3 (Tap 31532 16 (Some 10) 619 335)));
 (Merge (ReadZero.L 32179 752 338) (Merge (ReadZero.L 32177 745 70) (Merge (ReadZero.L 32175 743 1072) (Mask (ReadZero.L 32173 725 18) 0 (Tap 31513 16 (Some 11) 524 529))
 (Mask (ReadZero.L 32174 727 2) 1 (Tap 31519 16 (Some 11) 539 852)))
 (Mask (ReadZero.L 32176 728 5) 2 (Tap 31526 16 (Some 11) 573 409)))
 (Mask (ReadZero.L 32178 729 8) 3 (Tap 31532 16 (Some 11) 619 335)));
 (Merge (ReadZero.L 32237 752 339) (Merge (ReadZero.L 32235 745 71) (Merge (ReadZero.L 32233 743 1073) (Mask (ReadZero.L 32230 726 0) 0 (Tap 31513 16 (Some 12) 524 529))
 (Mask (ReadZero.L 32232 727 3) 1 (Tap 31519 16 (Some 12) 539 852)))
 (Mask (ReadZero.L 32234 728 6) 2 (Tap 31526 16 (Some 12) 573 409)))
 (Mask (ReadZero.L 32236 729 9) 3 (Tap 31532 16 (Some 12) 619 335)));
 (Merge (ReadZero.L 32293 752 340) (Merge (ReadZero.L 32291 745 72) (Merge (ReadZero.L 32289 743 1074) (Mask (ReadZero.L 32287 726 1) 0 (Tap 31513 16 (Some 13) 524 529))
 (Mask (ReadZero.L 32288 727 4) 1 (Tap 31519 16 (Some 13) 539 852)))
 (Mask (ReadZero.L 32290 728 7) 2 (Tap 31526 16 (Some 13) 573 409)))
 (Mask (ReadZero.L 32292 729 10) 3 (Tap 31532 16 (Some 13) 619 335)));
 (Merge (ReadZero.L 32349 753 0) (Merge (ReadZero.L 32347 745 73) (Merge (ReadZero.L 32345 743 1075) (Mask (ReadZero.L 32343 726 2) 0 (Tap 31513 16 (Some 14) 524 529))
 (Mask (ReadZero.L 32344 727 5) 1 (Tap 31519 16 (Some 14) 539 852)))
 (Mask (ReadZero.L 32346 728 8) 2 (Tap 31526 16 (Some 14) 573 409)))
 (Mask (ReadZero.L 32348 729 11) 3 (Tap 31532 16 (Some 14) 619 335)));
 (Merge (ReadZero.L 32407 753 1) (Merge (ReadZero.L 32405 745 74) (Merge (ReadZero.L 32402 743 1076) (Mask (ReadZero.L 32400 726 3) 0 (Tap 31513 16 (Some 15) 524 529))
 (Mask (ReadZero.L 32401 727 6) 1 (Tap 31519 16 (Some 15) 539 852)))
 (Mask (ReadZero.L 32404 728 9) 2 (Tap 31526 16 (Some 15) 573 409)))
 (Mask (ReadZero.L 32406 729 12) 3 (Tap 31532 16 (Some 15) 619 335)))] (Mask (ReadZero.L 0 0 0) 0 (Tap 0 1 None 0 0)).
Definition pages:=[524;539;573;619;725;726;727;728;729;743;745;752;753]%nat.
Lemma checked : let f:=cache pages in forallb (fun i=>verify f 165 fresh 4 (ports i)) (seq 0 16)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pins i : (i<16)%nat -> verify (cache pages) 165 fresh 4 (ports i)=true.
Proof. intro I. exact (proj1 (forallb_forall _ _) checked i (proj2 (in_seq 16 0 i) ltac:(lia))). Qed.
Lemma turn d st i : observed d st -> (i<16)%nat -> hit st (ports i) 127 ->
 exists k, (k<4)%nat /\ route st (ports i) k /\ data st (fresh k) 127.
Proof.
 intros H I. exact (proj2 (recover _ _ H pages 165 fresh 4 127 (ports i)
  ltac:(auto) ltac:(lia) (fun j J=>proj1 (input_port j J)) (pins i I))).
Qed.
End StqFastTypeQBStdWrite.
