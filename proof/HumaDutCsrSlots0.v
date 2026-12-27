From Coq Require Import List ZArith.
From Huma Require Import HumaDutBus HumaDutCsrRoute.
Import ListNotations Bus CsrRoute.
Local Open Scope Z_scope.
Definition bank27 := Field 232776 232789 100464 (Col 105531 2
  [Tap 200996 2 None 56%nat 69%nat;
   Tap 201844 2 None 56%nat 88%nat;
   Tap 202692 2 None 56%nat 107%nat;
   Tap 203343 2 None 56%nat 126%nat;
   Tap 204252 2 None 56%nat 145%nat;
   Tap 205159 2 None 56%nat 164%nat;
   Tap 205883 2 None 56%nat 183%nat;
   Tap 206418 2 None 16%nat 621%nat]
  105525 105526 362560 362561 95%nat 534%nat 105%nat 67%nat 109%nat 797%nat 256%nat 257%nat).
Lemma pin27 : wiring 27%nat bank27.
Proof.
  unfold wiring. split; [certify_column|]. split; [split; reflexivity|].
  split; [apply linked_all;vm_compute; repeat constructor|].
  split; [exists 846%nat, 810%nat;vm_compute;split;reflexivity|].
  split; [exists 846%nat, 823%nat|exists 837%nat, 287%nat];vm_compute;split;reflexivity.
Qed.

Definition bank28 := Field 232775 232788 232775 (Col 105616 32
  [Tap 201039 32 None 56%nat 72%nat;
   Tap 201887 32 None 56%nat 91%nat;
   Tap 202735 32 None 56%nat 110%nat;
   Tap 203380 32 None 56%nat 129%nat;
   Tap 204296 32 None 56%nat 148%nat;
   Tap 205209 32 None 56%nat 167%nat;
   Tap 205910 32 None 56%nat 186%nat;
   Tap 206443 32 None 16%nat 624%nat]
  105607 105613 362566 362567 95%nat 537%nat 105%nat 70%nat 109%nat 800%nat 262%nat 263%nat).
Lemma pin28 : wiring 28%nat bank28.
Proof.
  unfold wiring. split; [certify_column|]. split; [split; reflexivity|].
  split; [apply linked_all;vm_compute; repeat constructor|].
  split; [exists 846%nat, 809%nat;vm_compute;split;reflexivity|].
  split; [exists 846%nat, 822%nat|exists 846%nat, 809%nat];vm_compute;split;reflexivity.
Qed.

Definition bank32 := Field 232771 232784 232771 (Col 105559 32
  [Tap 201010 32 None 56%nat 70%nat;
   Tap 201858 32 None 56%nat 89%nat;
   Tap 202707 32 None 56%nat 108%nat;
   Tap 203358 32 None 56%nat 127%nat;
   Tap 204273 32 None 56%nat 146%nat;
   Tap 205180 32 None 56%nat 165%nat;
   Tap 205892 32 None 56%nat 184%nat;
   Tap 206425 32 None 16%nat 622%nat]
  105556 105557 362562 362563 95%nat 535%nat 105%nat 68%nat 109%nat 798%nat 258%nat 259%nat).
Lemma pin32 : wiring 32%nat bank32.
Proof.
  unfold wiring. split; [certify_column|]. split; [split; reflexivity|].
  split; [apply linked_all;vm_compute; repeat constructor|].
  split; [exists 846%nat, 805%nat;vm_compute;split;reflexivity|].
  split; [exists 846%nat, 818%nat|exists 846%nat, 805%nat];vm_compute;split;reflexivity.
Qed.

Definition bank33 := Field 232778 232791 100484 (Col 105585 32
  [Tap 201024 32 None 56%nat 71%nat;
   Tap 201873 32 None 56%nat 90%nat;
   Tap 202721 32 None 56%nat 109%nat;
   Tap 203369 32 None 56%nat 128%nat;
   Tap 204284 32 None 56%nat 147%nat;
   Tap 205198 32 None 56%nat 166%nat;
   Tap 205905 32 None 56%nat 185%nat;
   Tap 206439 32 None 16%nat 623%nat]
  105581 105583 362564 362565 95%nat 536%nat 105%nat 69%nat 109%nat 799%nat 260%nat 261%nat).
Lemma pin33 : wiring 33%nat bank33.
Proof.
  unfold wiring. split; [certify_column|]. split; [split; reflexivity|].
  split; [apply linked_all;vm_compute; repeat constructor|].
  split; [exists 846%nat, 812%nat;vm_compute;split;reflexivity|].
  split; [exists 846%nat, 825%nat|exists 837%nat, 283%nat];vm_compute;split;reflexivity.
Qed.
