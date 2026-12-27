From Coq Require Import List ZArith.
From Huma Require Import HumaDutBus.
Import ListNotations Bus.
Local Open Scope Z_scope.
Definition st_addr := Col 103992 32
  [Tap 232195 32 None 846%nat 229%nat;
   Tap 232230 32 None 846%nat 264%nat;
   Tap 232265 32 None 846%nat 299%nat;
   Tap 232300 32 None 846%nat 334%nat;
   Tap 232335 32 None 846%nat 369%nat;
   Tap 232370 32 None 846%nat 404%nat;
   Tap 232405 32 None 846%nat 439%nat;
   Tap 232440 32 None 846%nat 474%nat]
  103990 103991 362498 362499 57%nat 39%nat 95%nat 560%nat 105%nat 93%nat 194%nat 195%nat.
Lemma st_addr_checked : certified st_addr.
Proof. certify_column. Qed.
Definition st_width := Col 104019 6
  [Tap 232198 6 None 846%nat 232%nat;
   Tap 232233 6 None 846%nat 267%nat;
   Tap 232268 6 None 846%nat 302%nat;
   Tap 232303 6 None 846%nat 337%nat;
   Tap 232338 6 None 846%nat 372%nat;
   Tap 232373 6 None 846%nat 407%nat;
   Tap 232408 6 None 846%nat 442%nat;
   Tap 232443 6 None 846%nat 477%nat]
  104015 104016 362500 362501 57%nat 40%nat 95%nat 561%nat 105%nat 94%nat 196%nat 197%nat.
Lemma st_width_checked : certified st_width.
Proof. certify_column. Qed.
Definition st_data := Col 104048 32
  [Tap 232196 32 None 846%nat 230%nat;
   Tap 232231 32 None 846%nat 265%nat;
   Tap 232266 32 None 846%nat 300%nat;
   Tap 232301 32 None 846%nat 335%nat;
   Tap 232336 32 None 846%nat 370%nat;
   Tap 232371 32 None 846%nat 405%nat;
   Tap 232406 32 None 846%nat 440%nat;
   Tap 232441 32 None 846%nat 475%nat]
  104040 104046 362502 362503 57%nat 41%nat 95%nat 562%nat 105%nat 95%nat 198%nat 199%nat.
Lemma st_data_checked : certified st_data.
Proof. certify_column. Qed.
Definition ld_en := Col 103897 1
  [Tap 232192 1 None 846%nat 226%nat;
   Tap 232227 1 None 846%nat 261%nat;
   Tap 232262 1 None 846%nat 296%nat;
   Tap 232297 1 None 846%nat 331%nat;
   Tap 232332 1 None 846%nat 366%nat;
   Tap 232367 1 None 846%nat 401%nat;
   Tap 232402 1 None 846%nat 436%nat;
   Tap 232437 1 None 846%nat 471%nat]
  103888 103894 362488 362489 57%nat 34%nat 95%nat 555%nat 105%nat 88%nat 184%nat 185%nat.
Lemma ld_en_checked : certified ld_en.
Proof. certify_column. Qed.
