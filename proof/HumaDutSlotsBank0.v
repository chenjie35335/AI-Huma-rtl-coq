From Coq Require Import List ZArith.
From Huma Require Import HumaDutBus.
Import ListNotations Bus.
Local Open Scope Z_scope.
Definition valid := Col 104581 1
  [Tap 232806 8 (Some 0) 846%nat 840%nat;
   Tap 232806 8 (Some 1) 846%nat 840%nat;
   Tap 232806 8 (Some 2) 846%nat 840%nat;
   Tap 232806 8 (Some 3) 846%nat 840%nat;
   Tap 232806 8 (Some 4) 846%nat 840%nat;
   Tap 232806 8 (Some 5) 846%nat 840%nat;
   Tap 232806 8 (Some 6) 846%nat 840%nat;
   Tap 232806 8 (Some 7) 846%nat 840%nat]
  104568 104577 362538 362539 57%nat 59%nat 95%nat 580%nat 105%nat 113%nat 234%nat 235%nat.
Lemma valid_checked : certified valid.
Proof. certify_column. Qed.
Definition instruction := Col 104611 32
  [Tap 232168 32 None 846%nat 202%nat;
   Tap 232203 32 None 846%nat 237%nat;
   Tap 232238 32 None 846%nat 272%nat;
   Tap 232273 32 None 846%nat 307%nat;
   Tap 232308 32 None 846%nat 342%nat;
   Tap 232343 32 None 846%nat 377%nat;
   Tap 232378 32 None 846%nat 412%nat;
   Tap 232413 32 None 846%nat 447%nat]
  104603 104605 362540 362541 57%nat 60%nat 95%nat 581%nat 105%nat 114%nat 236%nat 237%nat.
Lemma instruction_checked : certified instruction.
Proof. certify_column. Qed.
Definition pc := Col 104617 32
  [Tap 232171 32 None 846%nat 205%nat;
   Tap 232206 32 None 846%nat 240%nat;
   Tap 232241 32 None 846%nat 275%nat;
   Tap 232276 32 None 846%nat 310%nat;
   Tap 232311 32 None 846%nat 345%nat;
   Tap 232346 32 None 846%nat 380%nat;
   Tap 232381 32 None 846%nat 415%nat;
   Tap 232416 32 None 846%nat 450%nat]
  104613 104614 362542 362543 57%nat 61%nat 95%nat 582%nat 105%nat 115%nat 238%nat 239%nat.
Lemma pc_checked : certified pc.
Proof. certify_column. Qed.
Definition nextpc := Col 104644 32
  [Tap 232170 32 None 846%nat 204%nat;
   Tap 232205 32 None 846%nat 239%nat;
   Tap 232240 32 None 846%nat 274%nat;
   Tap 232275 32 None 846%nat 309%nat;
   Tap 232310 32 None 846%nat 344%nat;
   Tap 232345 32 None 846%nat 379%nat;
   Tap 232380 32 None 846%nat 414%nat;
   Tap 232415 32 None 846%nat 449%nat]
  104638 104639 362544 362545 57%nat 62%nat 95%nat 583%nat 105%nat 116%nat 240%nat 241%nat.
Lemma nextpc_checked : certified nextpc.
Proof. certify_column. Qed.
