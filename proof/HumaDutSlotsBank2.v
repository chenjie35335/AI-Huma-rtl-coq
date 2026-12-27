From Coq Require Import List ZArith.
From Huma Require Import HumaDutBus.
Import ListNotations Bus.
Local Open Scope Z_scope.
Definition rs2_data := Col 104732 32
  [Tap 200675 32 None 105%nat 87%nat;
   Tap 201522 32 None 125%nat 230%nat;
   Tap 202370 32 None 130%nat 53%nat;
   Tap 203083 32 None 132%nat 142%nat;
   Tap 203899 32 None 133%nat 770%nat;
   Tap 204816 32 None 156%nat 483%nat;
   Tap 205681 32 None 158%nat 195%nat;
   Tap 206225 32 None 160%nat 553%nat]
  104730 104731 362552 362553 161%nat 593%nat 162%nat 469%nat 168%nat 75%nat 248%nat 249%nat.
Lemma rs2_data_checked : certified rs2_data.
Proof. certify_column. Qed.
Definition rs1_addr := Col 104672 5
  [Tap 232168 32 (Some 15) 846%nat 202%nat;
   Tap 232203 32 (Some 15) 846%nat 237%nat;
   Tap 232238 32 (Some 15) 846%nat 272%nat;
   Tap 232273 32 (Some 15) 846%nat 307%nat;
   Tap 232308 32 (Some 15) 846%nat 342%nat;
   Tap 232343 32 (Some 15) 846%nat 377%nat;
   Tap 232378 32 (Some 15) 846%nat 412%nat;
   Tap 232413 32 (Some 15) 846%nat 447%nat]
  104667 104671 362546 362547 57%nat 63%nat 95%nat 584%nat 105%nat 117%nat 242%nat 243%nat.
Lemma rs1_addr_checked : certified rs1_addr.
Proof. certify_column. Qed.
Definition rs2_addr := Col 104682 5
  [Tap 232168 32 (Some 20) 846%nat 202%nat;
   Tap 232203 32 (Some 20) 846%nat 237%nat;
   Tap 232238 32 (Some 20) 846%nat 272%nat;
   Tap 232273 32 (Some 20) 846%nat 307%nat;
   Tap 232308 32 (Some 20) 846%nat 342%nat;
   Tap 232343 32 (Some 20) 846%nat 377%nat;
   Tap 232378 32 (Some 20) 846%nat 412%nat;
   Tap 232413 32 (Some 20) 846%nat 447%nat]
  104673 104678 362548 362549 57%nat 64%nat 95%nat 585%nat 105%nat 118%nat 244%nat 245%nat.
Lemma rs2_addr_checked : certified rs2_addr.
Proof. certify_column. Qed.
Definition st_en := Col 103987 1
  [Tap 232197 1 None 846%nat 231%nat;
   Tap 232232 1 None 846%nat 266%nat;
   Tap 232267 1 None 846%nat 301%nat;
   Tap 232302 1 None 846%nat 336%nat;
   Tap 232337 1 None 846%nat 371%nat;
   Tap 232372 1 None 846%nat 406%nat;
   Tap 232407 1 None 846%nat 441%nat;
   Tap 232442 1 None 846%nat 476%nat]
  103976 103979 362496 362497 57%nat 38%nat 95%nat 559%nat 105%nat 92%nat 192%nat 193%nat.
Lemma st_en_checked : certified st_en.
Proof. certify_column. Qed.
