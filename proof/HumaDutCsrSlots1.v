From Coq Require Import List ZArith.
From Huma Require Import HumaDutBus HumaDutCsrRoute.
Import ListNotations Bus CsrRoute.
Local Open Scope Z_scope.
Definition bank34 := Field 232777 232790 100534 (Col 105732 32
  [Tap 201110 32 None 56%nat 77%nat;
   Tap 201959 32 None 56%nat 96%nat;
   Tap 202807 32 None 56%nat 115%nat;
   Tap 203464 32 None 56%nat 134%nat;
   Tap 204383 32 None 56%nat 153%nat;
   Tap 205288 32 None 56%nat 172%nat;
   Tap 205956 32 None 56%nat 191%nat;
   Tap 206488 32 None 16%nat 629%nat]
  105723 105728 362576 362577 95%nat 542%nat 105%nat 75%nat 109%nat 805%nat 272%nat 273%nat).
Lemma pin34 : wiring 34%nat bank34.
Proof.
  unfold wiring. split; [certify_column|]. split; [split; reflexivity|].
  split; [apply linked_all;vm_compute; repeat constructor|].
  split; [exists 846%nat, 811%nat;vm_compute;split;reflexivity|].
  split; [exists 846%nat, 824%nat|exists 832%nat, 419%nat];vm_compute;split;reflexivity.
Qed.

Definition bank35 := Field 232780 232793 100512 (Col 105691 32
  [Tap 201096 32 None 56%nat 76%nat;
   Tap 201944 32 None 56%nat 95%nat;
   Tap 202793 32 None 56%nat 114%nat;
   Tap 203451 32 None 56%nat 133%nat;
   Tap 204361 32 None 56%nat 152%nat;
   Tap 205267 32 None 56%nat 171%nat;
   Tap 205950 32 None 56%nat 190%nat;
   Tap 206484 32 None 16%nat 628%nat]
  105678 105682 362574 362575 95%nat 541%nat 105%nat 74%nat 109%nat 804%nat 270%nat 271%nat).
Lemma pin35 : wiring 35%nat bank35.
Proof.
  unfold wiring. split; [certify_column|]. split; [split; reflexivity|].
  split; [apply linked_all;vm_compute; repeat constructor|].
  split; [exists 846%nat, 814%nat;vm_compute;split;reflexivity|].
  split; [exists 846%nat, 827%nat|exists 833%nat, 32%nat];vm_compute;split;reflexivity.
Qed.

Definition bank37 := Field 232774 232787 100545 (Col 105792 32
  [Tap 201153 32 None 56%nat 80%nat;
   Tap 202002 32 None 56%nat 99%nat;
   Tap 202851 32 None 56%nat 118%nat;
   Tap 203497 32 None 56%nat 137%nat;
   Tap 204415 32 None 56%nat 156%nat;
   Tap 205326 32 None 56%nat 175%nat;
   Tap 205990 32 None 56%nat 194%nat;
   Tap 206515 32 None 16%nat 632%nat]
  105788 105791 362582 362583 95%nat 545%nat 105%nat 78%nat 109%nat 808%nat 278%nat 279%nat).
Lemma pin37 : wiring 37%nat bank37.
Proof.
  unfold wiring. split; [certify_column|]. split; [split; reflexivity|].
  split; [apply linked_all;vm_compute; repeat constructor|].
  split; [exists 846%nat, 808%nat;vm_compute;split;reflexivity|].
  split; [exists 846%nat, 821%nat|exists 834%nat, 504%nat];vm_compute;split;reflexivity.
Qed.

Definition bank38 := Field 232773 232786 100508 (Col 105675 32
  [Tap 201083 32 None 56%nat 75%nat;
   Tap 201930 32 None 56%nat 94%nat;
   Tap 202778 32 None 56%nat 113%nat;
   Tap 203430 32 None 56%nat 132%nat;
   Tap 204340 32 None 56%nat 151%nat;
   Tap 205246 32 None 56%nat 170%nat;
   Tap 205941 32 None 56%nat 189%nat;
   Tap 206470 32 None 16%nat 627%nat]
  105672 105674 362572 362573 95%nat 540%nat 105%nat 73%nat 109%nat 803%nat 268%nat 269%nat).
Lemma pin38 : wiring 38%nat bank38.
Proof.
  unfold wiring. split; [certify_column|]. split; [split; reflexivity|].
  split; [apply linked_all;vm_compute; repeat constructor|].
  split; [exists 846%nat, 807%nat;vm_compute;split;reflexivity|].
  split; [exists 846%nat, 820%nat|exists 834%nat, 503%nat];vm_compute;split;reflexivity.
Qed.
