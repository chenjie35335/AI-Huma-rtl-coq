From Coq Require Import List ZArith.
From Huma Require Import HumaDutBus.
Import ListNotations Bus.
Local Open Scope Z_scope.
Definition wen := Col 104753 1
  [Tap 234212 1 None 847%nat 890%nat;
   Tap 234213 1 None 847%nat 891%nat;
   Tap 234214 1 None 847%nat 892%nat;
   Tap 234215 1 None 847%nat 893%nat;
   Tap 234216 1 None 847%nat 894%nat;
   Tap 234217 1 None 847%nat 895%nat;
   Tap 234218 1 None 847%nat 896%nat;
   Tap 234219 1 None 847%nat 897%nat]
  104738 104744 362554 362555 57%nat 65%nat 95%nat 586%nat 105%nat 119%nat 250%nat 251%nat.
Lemma wen_checked : certified wen.
Proof. certify_column. Qed.
Definition rd_addr := Col 104781 5
  [Tap 234204 5 None 847%nat 882%nat;
   Tap 234205 5 None 847%nat 883%nat;
   Tap 234206 5 None 847%nat 884%nat;
   Tap 234207 5 None 847%nat 885%nat;
   Tap 234208 5 None 847%nat 886%nat;
   Tap 234209 5 None 847%nat 887%nat;
   Tap 234210 5 None 847%nat 888%nat;
   Tap 234211 5 None 847%nat 889%nat]
  104763 104772 362556 362557 57%nat 66%nat 95%nat 587%nat 105%nat 120%nat 252%nat 253%nat.
Lemma rd_addr_checked : certified rd_addr.
Proof. certify_column. Qed.
Definition rd_data := Col 104791 32
  [Tap 173792 32 None 110%nat 471%nat;
   Tap 173805 32 None 110%nat 472%nat;
   Tap 173818 32 None 110%nat 473%nat;
   Tap 173830 32 None 110%nat 474%nat;
   Tap 173842 32 None 110%nat 475%nat;
   Tap 173855 32 None 110%nat 476%nat;
   Tap 173867 32 None 110%nat 477%nat;
   Tap 173879 32 None 110%nat 478%nat]
  104789 104790 362558 362559 116%nat 397%nat 120%nat 123%nat 122%nat 688%nat 254%nat 255%nat.
Lemma rd_data_checked : certified rd_data.
Proof. certify_column. Qed.
Definition rs1_data := Col 104712 32
  [Tap 200629 32 None 105%nat 86%nat;
   Tap 201477 32 None 125%nat 229%nat;
   Tap 202325 32 None 130%nat 52%nat;
   Tap 203078 32 None 132%nat 141%nat;
   Tap 203858 32 None 133%nat 769%nat;
   Tap 204768 32 None 156%nat 482%nat;
   Tap 205655 32 None 158%nat 194%nat;
   Tap 206194 32 None 160%nat 552%nat]
  104699 104705 362550 362551 161%nat 592%nat 162%nat 468%nat 168%nat 74%nat 246%nat 247%nat.
Lemma rs1_data_checked : certified rs1_data.
Proof. certify_column. Qed.
