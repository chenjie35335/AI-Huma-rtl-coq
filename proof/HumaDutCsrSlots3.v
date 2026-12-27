From Coq Require Import List ZArith.
From Huma Require Import HumaDutBus HumaDutCsrRoute.
Import ListNotations Bus CsrRoute.
Local Open Scope Z_scope.
Definition bank43 := Field 232772 232785 100494 (Col 105650 32
  [Tap 201067 32 None 56%nat 74%nat;
   Tap 201917 32 None 56%nat 93%nat;
   Tap 202764 32 None 56%nat 112%nat;
   Tap 203409 32 None 56%nat 131%nat;
   Tap 204319 32 None 56%nat 150%nat;
   Tap 205231 32 None 56%nat 169%nat;
   Tap 205928 32 None 56%nat 188%nat;
   Tap 206463 32 None 16%nat 626%nat]
  105642 105645 362570 362571 95%nat 539%nat 105%nat 72%nat 109%nat 802%nat 266%nat 267%nat).
Lemma pin43 : wiring 43%nat bank43.
Proof.
  unfold wiring. split; [certify_column|]. split; [split; reflexivity|].
  split; [apply linked_all;vm_compute; repeat constructor|].
  split; [exists 846%nat, 806%nat;vm_compute;split;reflexivity|].
  split; [exists 846%nat, 819%nat|exists 833%nat, 49%nat];vm_compute;split;reflexivity.
Qed.

Definition bank45 := Field 232801 232795 100656 (Col 106519 32
  [Tap 201225 32 None 56%nat 85%nat;
   Tap 202073 32 None 56%nat 104%nat;
   Tap 202922 32 None 56%nat 123%nat;
   Tap 203582 32 None 56%nat 142%nat;
   Tap 204500 32 None 56%nat 161%nat;
   Tap 205411 32 None 56%nat 180%nat;
   Tap 206038 32 None 56%nat 199%nat;
   Tap 206560 32 None 16%nat 637%nat]
  106516 106517 362592 362593 95%nat 550%nat 105%nat 83%nat 109%nat 813%nat 288%nat 289%nat).
Lemma pin45 : wiring 45%nat bank45.
Proof.
  unfold wiring. split; [certify_column|]. split; [split; reflexivity|].
  split; [apply linked_all;vm_compute; repeat constructor|].
  split; [exists 846%nat, 835%nat;vm_compute;split;reflexivity|].
  split; [exists 846%nat, 829%nat|exists 837%nat, 285%nat];vm_compute;split;reflexivity.
Qed.

Definition bank46 := Field 232805 232799 100618 (Col 106457 32
  [Tap 201183 32 None 56%nat 82%nat;
   Tap 202030 32 None 56%nat 101%nat;
   Tap 202879 32 None 56%nat 120%nat;
   Tap 203538 32 None 56%nat 139%nat;
   Tap 204450 32 None 56%nat 158%nat;
   Tap 205354 32 None 56%nat 177%nat;
   Tap 206004 32 None 56%nat 196%nat;
   Tap 206533 32 None 16%nat 634%nat]
  106452 106456 362586 362587 95%nat 547%nat 105%nat 80%nat 109%nat 810%nat 282%nat 283%nat).
Lemma pin46 : wiring 46%nat bank46.
Proof.
  unfold wiring. split; [certify_column|]. split; [split; reflexivity|].
  split; [apply linked_all;vm_compute; repeat constructor|].
  split; [exists 846%nat, 839%nat;vm_compute;split;reflexivity|].
  split; [exists 846%nat, 833%nat|exists 832%nat, 430%nat];vm_compute;split;reflexivity.
Qed.

Definition bank47 := Field 232802 232796 100646 (Col 106513 32
  [Tap 201211 32 None 56%nat 84%nat;
   Tap 202059 32 None 56%nat 103%nat;
   Tap 202907 32 None 56%nat 122%nat;
   Tap 203571 32 None 56%nat 141%nat;
   Tap 204490 32 None 56%nat 160%nat;
   Tap 205396 32 None 56%nat 179%nat;
   Tap 206022 32 None 56%nat 198%nat;
   Tap 206553 32 None 16%nat 636%nat]
  106505 106506 362590 362591 95%nat 549%nat 105%nat 82%nat 109%nat 812%nat 286%nat 287%nat).
Lemma pin47 : wiring 47%nat bank47.
Proof.
  unfold wiring. split; [certify_column|]. split; [split; reflexivity|].
  split; [apply linked_all;vm_compute; repeat constructor|].
  split; [exists 846%nat, 836%nat;vm_compute;split;reflexivity|].
  split; [exists 846%nat, 830%nat|exists 837%nat, 281%nat];vm_compute;split;reflexivity.
Qed.
