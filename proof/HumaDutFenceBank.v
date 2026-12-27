From Coq Require Import List ZArith.
From Huma Require Import HumaDutBus.
Import ListNotations Bus.
Local Open Scope Z_scope.
Definition fencei := Col 104092 1
  [Tap 232165 1 None 846%nat 199%nat;
   Tap 232200 1 None 846%nat 234%nat;
   Tap 232235 1 None 846%nat 269%nat;
   Tap 232270 1 None 846%nat 304%nat;
   Tap 232305 1 None 846%nat 339%nat;
   Tap 232340 1 None 846%nat 374%nat;
   Tap 232375 1 None 846%nat 409%nat;
   Tap 232410 1 None 846%nat 444%nat]
  104078 104083 362506 362507 57%nat 43%nat 95%nat 564%nat 105%nat 97%nat 202%nat 203%nat.
Lemma fencei_checked : certified fencei.
Proof. certify_column. Qed.
Definition sfence := Col 104150 1
  [Tap 232194 1 None 846%nat 228%nat;
   Tap 232229 1 None 846%nat 263%nat;
   Tap 232264 1 None 846%nat 298%nat;
   Tap 232299 1 None 846%nat 333%nat;
   Tap 232334 1 None 846%nat 368%nat;
   Tap 232369 1 None 846%nat 403%nat;
   Tap 232404 1 None 846%nat 438%nat;
   Tap 232439 1 None 846%nat 473%nat]
  104138 104147 362508 362509 57%nat 44%nat 95%nat 565%nat 105%nat 98%nat 204%nat 205%nat.
Lemma sfence_checked : certified sfence.
Proof. certify_column. Qed.
