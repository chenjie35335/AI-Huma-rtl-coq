From Coq Require Import List ZArith.
From Huma Require Import HumaDutBus.
Import ListNotations Bus.
Local Open Scope Z_scope.
Definition pav := Col 104544 1
  [Tap 232166 1 None 846%nat 200%nat;
   Tap 232201 1 None 846%nat 235%nat;
   Tap 232236 1 None 846%nat 270%nat;
   Tap 232271 1 None 846%nat 305%nat;
   Tap 232306 1 None 846%nat 340%nat;
   Tap 232341 1 None 846%nat 375%nat;
   Tap 232376 1 None 846%nat 410%nat;
   Tap 232411 1 None 846%nat 445%nat]
  104527 104535 362534 362535 57%nat 57%nat 95%nat 578%nat 105%nat 111%nat 230%nat 231%nat.
Lemma pav_checked : certified pav.
Proof. certify_column. Qed.
Definition paa := Col 104556 32
  [Tap 232169 32 None 846%nat 203%nat;
   Tap 232204 32 None 846%nat 238%nat;
   Tap 232239 32 None 846%nat 273%nat;
   Tap 232274 32 None 846%nat 308%nat;
   Tap 232309 32 None 846%nat 343%nat;
   Tap 232344 32 None 846%nat 378%nat;
   Tap 232379 32 None 846%nat 413%nat;
   Tap 232414 32 None 846%nat 448%nat]
  104554 104555 362536 362537 57%nat 58%nat 95%nat 579%nat 105%nat 112%nat 232%nat 233%nat.
Lemma paa_checked : certified paa.
Proof. certify_column. Qed.
