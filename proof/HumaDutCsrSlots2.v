From Coq Require Import List ZArith.
From Huma Require Import HumaDutBus HumaDutCsrRoute.
Import ListNotations Bus CsrRoute.
Local Open Scope Z_scope.
Definition bank39 := Field 232770 232783 100542 (Col 105740 32
  [Tap 201125 32 None 56%nat 78%nat;
   Tap 201973 32 None 56%nat 97%nat;
   Tap 202821 32 None 56%nat 116%nat;
   Tap 203475 32 None 56%nat 135%nat;
   Tap 204393 32 None 56%nat 154%nat;
   Tap 205304 32 None 56%nat 173%nat;
   Tap 205971 32 None 56%nat 192%nat;
   Tap 206503 32 None 16%nat 630%nat]
  105734 105735 362578 362579 95%nat 543%nat 105%nat 76%nat 109%nat 806%nat 274%nat 275%nat).
Lemma pin39 : wiring 39%nat bank39.
Proof.
  unfold wiring. split; [certify_column|]. split; [split; reflexivity|].
  split; [apply linked_all;vm_compute; repeat constructor|].
  split; [exists 846%nat, 804%nat;vm_compute;split;reflexivity|].
  split; [exists 846%nat, 817%nat|exists 837%nat, 282%nat];vm_compute;split;reflexivity.
Qed.

Definition bank40 := Field 232768 232781 100543 (Col 105766 32
  [Tap 201139 32 None 56%nat 79%nat;
   Tap 201987 32 None 56%nat 98%nat;
   Tap 202836 32 None 56%nat 117%nat;
   Tap 203486 32 None 56%nat 136%nat;
   Tap 204404 32 None 56%nat 155%nat;
   Tap 205315 32 None 56%nat 174%nat;
   Tap 205975 32 None 56%nat 193%nat;
   Tap 206508 32 None 16%nat 631%nat]
  105759 105760 362580 362581 95%nat 544%nat 105%nat 77%nat 109%nat 807%nat 276%nat 277%nat).
Lemma pin40 : wiring 40%nat bank40.
Proof.
  unfold wiring. split; [certify_column|]. split; [split; reflexivity|].
  split; [apply linked_all;vm_compute; repeat constructor|].
  split; [exists 846%nat, 802%nat;vm_compute;split;reflexivity|].
  split; [exists 846%nat, 815%nat|exists 837%nat, 284%nat];vm_compute;split;reflexivity.
Qed.

Definition bank41 := Field 232779 232792 100551 (Col 105805 32
  [Tap 201168 32 None 56%nat 81%nat;
   Tap 202017 32 None 56%nat 100%nat;
   Tap 202864 32 None 56%nat 119%nat;
   Tap 203517 32 None 56%nat 138%nat;
   Tap 204428 32 None 56%nat 157%nat;
   Tap 205337 32 None 56%nat 176%nat;
   Tap 205995 32 None 56%nat 195%nat;
   Tap 206529 32 None 16%nat 633%nat]
  105793 105799 362584 362585 95%nat 546%nat 105%nat 79%nat 109%nat 809%nat 280%nat 281%nat).
Lemma pin41 : wiring 41%nat bank41.
Proof.
  unfold wiring. split; [certify_column|]. split; [split; reflexivity|].
  split; [apply linked_all;vm_compute; repeat constructor|].
  split; [exists 846%nat, 813%nat;vm_compute;split;reflexivity|].
  split; [exists 846%nat, 826%nat|exists 840%nat, 203%nat];vm_compute;split;reflexivity.
Qed.

Definition bank42 := Field 232769 232782 100485 (Col 105624 32
  [Tap 201053 32 None 56%nat 73%nat;
   Tap 201901 32 None 56%nat 92%nat;
   Tap 202751 32 None 56%nat 111%nat;
   Tap 203391 32 None 56%nat 130%nat;
   Tap 204307 32 None 56%nat 149%nat;
   Tap 205220 32 None 56%nat 168%nat;
   Tap 205926 32 None 56%nat 187%nat;
   Tap 206458 32 None 16%nat 625%nat]
  105617 105618 362568 362569 95%nat 538%nat 105%nat 71%nat 109%nat 801%nat 264%nat 265%nat).
Lemma pin42 : wiring 42%nat bank42.
Proof.
  unfold wiring. split; [certify_column|]. split; [split; reflexivity|].
  split; [apply linked_all;vm_compute; repeat constructor|].
  split; [exists 846%nat, 803%nat;vm_compute;split;reflexivity|].
  split; [exists 846%nat, 816%nat|exists 833%nat, 48%nat];vm_compute;split;reflexivity.
Qed.
