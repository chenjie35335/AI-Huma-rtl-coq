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
Module StqFastTypeQBStdCompact.
Definition ports i:=nth i [
 (Merge (ReadZero.L 224501 650 973) (Merge (ReadZero.L 224499 649 738) (Merge (ReadZero.L 224497 649 100) (Merge (ReadZero.L 224495 644 336) (Merge (ReadZero.L 224493 643 554) (Merge (ReadZero.L 224491 642 644) (Merge (ReadZero.L 224489 641 455) (Mask (ReadZero.L 224487 626 4) 0 (Tap 224470 1 None 444 41))
 (Mask (ReadZero.L 224488 628 3) 1 (Tap 224472 1 None 456 900)))
 (Mask (ReadZero.L 224490 630 2) 2 (Tap 224474 1 None 459 81)))
 (Mask (ReadZero.L 224492 632 1) 3 (Tap 224476 1 None 459 141)))
 (Mask (ReadZero.L 224494 634 0) 4 (Tap 224478 1 None 459 201)))
 (Mask (ReadZero.L 224496 635 13) 5 (Tap 224480 1 None 459 261)))
 (Mask (ReadZero.L 224498 637 12) 6 (Tap 224482 1 None 460 34)))
 (Mask (ReadZero.L 224500 639 11) 7 (Tap 224485 1 None 460 94)));
 (Merge (ReadZero.L 224537 650 974) (Merge (ReadZero.L 224534 649 739) (Merge (ReadZero.L 224532 649 101) (Merge (ReadZero.L 224530 644 337) (Merge (ReadZero.L 224528 643 555) (Merge (ReadZero.L 224526 642 645) (Merge (ReadZero.L 224523 641 456) (Mask (ReadZero.L 224521 626 5) 0 (Tap 224503 1 None 444 42))
 (Mask (ReadZero.L 224522 628 4) 1 (Tap 224505 1 None 456 901)))
 (Mask (ReadZero.L 224524 630 3) 2 (Tap 224507 1 None 459 82)))
 (Mask (ReadZero.L 224527 632 2) 3 (Tap 224509 1 None 459 142)))
 (Mask (ReadZero.L 224529 634 1) 4 (Tap 224512 1 None 459 202)))
 (Mask (ReadZero.L 224531 636 0) 5 (Tap 224514 1 None 459 262)))
 (Mask (ReadZero.L 224533 637 13) 6 (Tap 224516 1 None 460 35)))
 (Mask (ReadZero.L 224535 639 12) 7 (Tap 224519 1 None 460 95)));
 (Merge (ReadZero.L 224571 650 975) (Merge (ReadZero.L 224568 649 740) (Merge (ReadZero.L 224566 649 102) (Merge (ReadZero.L 224564 644 338) (Merge (ReadZero.L 224562 643 556) (Merge (ReadZero.L 224560 642 646) (Merge (ReadZero.L 224558 641 457) (Mask (ReadZero.L 224556 626 6) 0 (Tap 224540 1 None 444 43))
 (Mask (ReadZero.L 224557 628 5) 1 (Tap 224542 1 None 456 902)))
 (Mask (ReadZero.L 224559 630 4) 2 (Tap 224544 1 None 459 83)))
 (Mask (ReadZero.L 224561 632 3) 3 (Tap 224546 1 None 459 143)))
 (Mask (ReadZero.L 224563 634 2) 4 (Tap 224548 1 None 459 203)))
 (Mask (ReadZero.L 224565 636 1) 5 (Tap 224550 1 None 459 263)))
 (Mask (ReadZero.L 224567 638 0) 6 (Tap 224552 1 None 460 36)))
 (Mask (ReadZero.L 224569 639 13) 7 (Tap 224554 1 None 460 96)));
 (Merge (ReadZero.L 224607 650 976) (Merge (ReadZero.L 224604 649 741) (Merge (ReadZero.L 224602 649 103) (Merge (ReadZero.L 224600 644 339) (Merge (ReadZero.L 224598 643 557) (Merge (ReadZero.L 224596 642 647) (Merge (ReadZero.L 224594 641 458) (Mask (ReadZero.L 224592 626 7) 0 (Tap 224574 1 None 444 44))
 (Mask (ReadZero.L 224593 628 6) 1 (Tap 224576 1 None 456 903)))
 (Mask (ReadZero.L 224595 630 5) 2 (Tap 224578 1 None 459 84)))
 (Mask (ReadZero.L 224597 632 4) 3 (Tap 224580 1 None 459 144)))
 (Mask (ReadZero.L 224599 634 3) 4 (Tap 224583 1 None 459 204)))
 (Mask (ReadZero.L 224601 636 2) 5 (Tap 224585 1 None 459 264)))
 (Mask (ReadZero.L 224603 638 1) 6 (Tap 224587 1 None 460 37)))
 (Mask (ReadZero.L 224605 640 0) 7 (Tap 224590 1 None 460 97)))] (Mask (ReadZero.L 0 0 0) 0 (Tap 0 1 None 0 0)).
Definition pages:=[444;456;459;460;626;628;630;632;634;635;636;637;638;639;640;641;642;643;644;649;650]%nat.
Lemma checked : let f:=cache pages in forallb (fun i=>verify f 168 compact 8 (ports i)) (seq 0 4)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pins i : (i<4)%nat -> verify (cache pages) 168 compact 8 (ports i)=true.
Proof. intro I. exact (proj1 (forallb_forall _ _) checked i (proj2 (in_seq 4 0 i) ltac:(lia))). Qed.
Lemma turn d st i : observed d st -> (i<4)%nat -> hit st (ports i) 130 ->
 exists k, (k<8)%nat /\ route st (ports i) k /\ data st (compact k) 130.
Proof.
 intros H I. exact (proj2 (recover _ _ H pages 168 compact 8 130 (ports i)
  ltac:(auto) ltac:(lia) (fun j J=>proj1 (lane j J)) (pins i I))).
Qed.
End StqFastTypeQBStdCompact.
