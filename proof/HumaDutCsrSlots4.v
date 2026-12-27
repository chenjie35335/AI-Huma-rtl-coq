From Coq Require Import List ZArith.
From Huma Require Import HumaDutBus HumaDutCsrRoute.
Import ListNotations Bus CsrRoute.
Local Open Scope Z_scope.
Definition bank48 := Field 232804 232798 100661 (Col 106546 32
  [Tap 201239 32 None 56%nat 86%nat;
   Tap 202088 32 None 56%nat 105%nat;
   Tap 202936 32 None 56%nat 124%nat;
   Tap 203593 32 None 56%nat 143%nat;
   Tap 204511 32 None 56%nat 162%nat;
   Tap 205422 32 None 56%nat 181%nat;
   Tap 206040 32 None 56%nat 200%nat;
   Tap 206574 32 None 16%nat 638%nat]
  106541 106542 362594 362595 95%nat 551%nat 105%nat 84%nat 109%nat 814%nat 290%nat 291%nat).
Lemma pin48 : wiring 48%nat bank48.
Proof.
  unfold wiring. split; [certify_column|]. split; [split; reflexivity|].
  split; [apply linked_all;vm_compute; repeat constructor|].
  split; [exists 846%nat, 838%nat;vm_compute;split;reflexivity|].
  split; [exists 846%nat, 832%nat|exists 840%nat, 204%nat];vm_compute;split;reflexivity.
Qed.

Definition bank52 := Field 232803 232797 100633 (Col 106483 32
  [Tap 201196 32 None 56%nat 83%nat;
   Tap 202045 32 None 56%nat 102%nat;
   Tap 202893 32 None 56%nat 121%nat;
   Tap 203559 32 None 56%nat 140%nat;
   Tap 204471 32 None 56%nat 159%nat;
   Tap 205375 32 None 56%nat 178%nat;
   Tap 206017 32 None 56%nat 197%nat;
   Tap 206548 32 None 16%nat 635%nat]
  106475 106480 362588 362589 95%nat 548%nat 105%nat 81%nat 109%nat 811%nat 284%nat 285%nat).
Lemma pin52 : wiring 52%nat bank52.
Proof.
  unfold wiring. split; [certify_column|]. split; [split; reflexivity|].
  split; [apply linked_all;vm_compute; repeat constructor|].
  split; [exists 846%nat, 837%nat;vm_compute;split;reflexivity|].
  split; [exists 846%nat, 831%nat|exists 832%nat, 432%nat];vm_compute;split;reflexivity.
Qed.

Definition bank53 := Field 232800 232794 100662 (Col 106574 32
  [Tap 201254 32 None 56%nat 87%nat;
   Tap 202102 32 None 56%nat 106%nat;
   Tap 202950 32 None 56%nat 125%nat;
   Tap 203604 32 None 56%nat 144%nat;
   Tap 204522 32 None 56%nat 163%nat;
   Tap 205433 32 None 56%nat 182%nat;
   Tap 206053 32 None 56%nat 201%nat;
   Tap 206578 32 None 16%nat 639%nat]
  106567 106573 362596 362597 95%nat 552%nat 105%nat 85%nat 109%nat 815%nat 292%nat 293%nat).
Lemma pin53 : wiring 53%nat bank53.
Proof.
  unfold wiring. split; [certify_column|]. split; [split; reflexivity|].
  split; [apply linked_all;vm_compute; repeat constructor|].
  split; [exists 846%nat, 834%nat;vm_compute;split;reflexivity|].
  split; [exists 846%nat, 828%nat|exists 832%nat, 433%nat];vm_compute;split;reflexivity.
Qed.
