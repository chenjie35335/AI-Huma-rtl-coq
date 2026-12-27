From Coq Require Import List ZArith.
From Huma Require Import HumaDutBus.
Import ListNotations Bus.
Local Open Scope Z_scope.
Definition p0v := Col 104223 1
  [Tap 232185 1 None 846%nat 219%nat;
   Tap 232220 1 None 846%nat 254%nat;
   Tap 232255 1 None 846%nat 289%nat;
   Tap 232290 1 None 846%nat 324%nat;
   Tap 232325 1 None 846%nat 359%nat;
   Tap 232360 1 None 846%nat 394%nat;
   Tap 232395 1 None 846%nat 429%nat;
   Tap 232430 1 None 846%nat 464%nat]
  104211 104215 362510 362511 57%nat 45%nat 95%nat 566%nat 105%nat 99%nat 206%nat 207%nat.
Lemma p0v_checked : certified p0v.
Proof. certify_column. Qed.
Definition p0a := Col 104252 32
  [Tap 232173 32 None 846%nat 207%nat;
   Tap 232208 32 None 846%nat 242%nat;
   Tap 232243 32 None 846%nat 277%nat;
   Tap 232278 32 None 846%nat 312%nat;
   Tap 232313 32 None 846%nat 347%nat;
   Tap 232348 32 None 846%nat 382%nat;
   Tap 232383 32 None 846%nat 417%nat;
   Tap 232418 32 None 846%nat 452%nat]
  104239 104243 362512 362513 57%nat 46%nat 95%nat 567%nat 105%nat 100%nat 208%nat 209%nat.
Lemma p0a_checked : certified p0a.
Proof. certify_column. Qed.
Definition p1v := Col 104293 1
  [Tap 232186 1 None 846%nat 220%nat;
   Tap 232221 1 None 846%nat 255%nat;
   Tap 232256 1 None 846%nat 290%nat;
   Tap 232291 1 None 846%nat 325%nat;
   Tap 232326 1 None 846%nat 360%nat;
   Tap 232361 1 None 846%nat 395%nat;
   Tap 232396 1 None 846%nat 430%nat;
   Tap 232431 1 None 846%nat 465%nat]
  104276 104285 362516 362517 57%nat 48%nat 95%nat 569%nat 105%nat 102%nat 212%nat 213%nat.
Lemma p1v_checked : certified p1v.
Proof. certify_column. Qed.
Definition p1a := Col 104318 32
  [Tap 232174 32 None 846%nat 208%nat;
   Tap 232209 32 None 846%nat 243%nat;
   Tap 232244 32 None 846%nat 278%nat;
   Tap 232279 32 None 846%nat 313%nat;
   Tap 232314 32 None 846%nat 348%nat;
   Tap 232349 32 None 846%nat 383%nat;
   Tap 232384 32 None 846%nat 418%nat;
   Tap 232419 32 None 846%nat 453%nat]
  104305 104314 362518 362519 57%nat 49%nat 95%nat 570%nat 105%nat 103%nat 214%nat 215%nat.
Lemma p1a_checked : certified p1a.
Proof. certify_column. Qed.
