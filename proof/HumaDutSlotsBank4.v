From Coq Require Import List ZArith.
From Huma Require Import HumaDutBus.
Import ListNotations Bus.
Local Open Scope Z_scope.
Definition ld_addr := Col 103928 32
  [Tap 232190 32 None 846%nat 224%nat;
   Tap 232225 32 None 846%nat 259%nat;
   Tap 232260 32 None 846%nat 294%nat;
   Tap 232295 32 None 846%nat 329%nat;
   Tap 232330 32 None 846%nat 364%nat;
   Tap 232365 32 None 846%nat 399%nat;
   Tap 232400 32 None 846%nat 434%nat;
   Tap 232435 32 None 846%nat 469%nat]
  103916 103922 362490 362491 57%nat 35%nat 95%nat 556%nat 105%nat 89%nat 186%nat 187%nat.
Lemma ld_addr_checked : certified ld_addr.
Proof. certify_column. Qed.
Definition ld_width := Col 103961 6
  [Tap 232193 6 None 846%nat 227%nat;
   Tap 232228 6 None 846%nat 262%nat;
   Tap 232263 6 None 846%nat 297%nat;
   Tap 232298 6 None 846%nat 332%nat;
   Tap 232333 6 None 846%nat 367%nat;
   Tap 232368 6 None 846%nat 402%nat;
   Tap 232403 6 None 846%nat 437%nat;
   Tap 232438 6 None 846%nat 472%nat]
  103949 103955 362492 362493 57%nat 36%nat 95%nat 557%nat 105%nat 90%nat 188%nat 189%nat.
Lemma ld_width_checked : certified ld_width.
Proof. certify_column. Qed.
Definition ld_data := Col 103971 32
  [Tap 232191 32 None 846%nat 225%nat;
   Tap 232226 32 None 846%nat 260%nat;
   Tap 232261 32 None 846%nat 295%nat;
   Tap 232296 32 None 846%nat 330%nat;
   Tap 232331 32 None 846%nat 365%nat;
   Tap 232366 32 None 846%nat 400%nat;
   Tap 232401 32 None 846%nat 435%nat;
   Tap 232436 32 None 846%nat 470%nat]
  103969 103970 362494 362495 57%nat 37%nat 95%nat 558%nat 105%nat 91%nat 190%nat 191%nat.
Lemma ld_data_checked : certified ld_data.
Proof. certify_column. Qed.
