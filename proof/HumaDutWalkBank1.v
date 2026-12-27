From Coq Require Import List ZArith.
From Huma Require Import HumaDutBus.
Import ListNotations Bus.
Local Open Scope Z_scope.
Definition p2v := Col 104408 1
  [Tap 232188 1 None 846%nat 222%nat;
   Tap 232223 1 None 846%nat 257%nat;
   Tap 232258 1 None 846%nat 292%nat;
   Tap 232293 1 None 846%nat 327%nat;
   Tap 232328 1 None 846%nat 362%nat;
   Tap 232363 1 None 846%nat 397%nat;
   Tap 232398 1 None 846%nat 432%nat;
   Tap 232433 1 None 846%nat 467%nat]
  104402 104403 362522 362523 57%nat 51%nat 95%nat 572%nat 105%nat 105%nat 218%nat 219%nat.
Lemma p2v_checked : certified p2v.
Proof. certify_column. Qed.
Definition p2a := Col 104436 32
  [Tap 232176 32 None 846%nat 210%nat;
   Tap 232211 32 None 846%nat 245%nat;
   Tap 232246 32 None 846%nat 280%nat;
   Tap 232281 32 None 846%nat 315%nat;
   Tap 232316 32 None 846%nat 350%nat;
   Tap 232351 32 None 846%nat 385%nat;
   Tap 232386 32 None 846%nat 420%nat;
   Tap 232421 32 None 846%nat 455%nat]
  104429 104435 362524 362525 57%nat 52%nat 95%nat 573%nat 105%nat 106%nat 220%nat 221%nat.
Lemma p2a_checked : certified p2a.
Proof. certify_column. Qed.
Definition p3v := Col 104473 1
  [Tap 232189 1 None 846%nat 223%nat;
   Tap 232224 1 None 846%nat 258%nat;
   Tap 232259 1 None 846%nat 293%nat;
   Tap 232294 1 None 846%nat 328%nat;
   Tap 232329 1 None 846%nat 363%nat;
   Tap 232364 1 None 846%nat 398%nat;
   Tap 232399 1 None 846%nat 433%nat;
   Tap 232434 1 None 846%nat 468%nat]
  104462 104467 362528 362529 57%nat 54%nat 95%nat 575%nat 105%nat 108%nat 224%nat 225%nat.
Lemma p3v_checked : certified p3v.
Proof. certify_column. Qed.
Definition p3a := Col 104495 32
  [Tap 232177 32 None 846%nat 211%nat;
   Tap 232212 32 None 846%nat 246%nat;
   Tap 232247 32 None 846%nat 281%nat;
   Tap 232282 32 None 846%nat 316%nat;
   Tap 232317 32 None 846%nat 351%nat;
   Tap 232352 32 None 846%nat 386%nat;
   Tap 232387 32 None 846%nat 421%nat;
   Tap 232422 32 None 846%nat 456%nat]
  104493 104494 362530 362531 57%nat 55%nat 95%nat 576%nat 105%nat 109%nat 226%nat 227%nat.
Lemma p3a_checked : certified p3a.
Proof. certify_column. Qed.
