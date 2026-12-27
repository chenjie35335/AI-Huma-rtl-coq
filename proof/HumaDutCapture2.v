From Coq Require Import List ZArith.
From Huma Require Import HumaDutBus HumaDutCapture HumaDutSlotsBank0 HumaDutSlotsBank1
  HumaDutSlotsBank2 HumaDutSlotsBank3 HumaDutSlotsBank4.
Import ListNotations Bus Capture.
Local Open Scope Z_scope.
Definition st_en_in := [
  Tap 174742 1 None 322%nat 753%nat;
  Tap 174785 1 None 343%nat 161%nat;
  Tap 174826 1 None 352%nat 217%nat;
  Tap 174866 1 None 357%nat 320%nat;
  Tap 174907 1 None 360%nat 106%nat;
  Tap 174944 1 None 378%nat 39%nat;
  Tap 174981 1 None 383%nat 768%nat;
  Tap 175021 1 None 388%nat 385%nat].
Lemma st_en_ff : checked st_en st_en_in.
Proof. certify_ff. Qed.
Definition st_addr_in := [
  Tap 174735 166 (Some 87) 250%nat 246%nat;
  Tap 174777 166 (Some 87) 250%nat 263%nat;
  Tap 174820 166 (Some 87) 250%nat 280%nat;
  Tap 174859 166 (Some 87) 250%nat 297%nat;
  Tap 174901 166 (Some 87) 250%nat 314%nat;
  Tap 174938 166 (Some 87) 250%nat 331%nat;
  Tap 174974 166 (Some 87) 250%nat 348%nat;
  Tap 175014 166 (Some 87) 250%nat 365%nat].
Lemma st_addr_ff : checked st_addr st_addr_in.
Proof. certify_ff. Qed.
Definition st_width_in := [
  Tap 344913 4 (Some 0) 266%nat 59%nat;
  Tap 344298 4 (Some 0) 266%nat 72%nat;
  Tap 343665 4 (Some 0) 266%nat 85%nat;
  Tap 343023 4 (Some 0) 266%nat 98%nat;
  Tap 342364 4 (Some 0) 266%nat 111%nat;
  Tap 341700 4 (Some 0) 266%nat 124%nat;
  Tap 341033 4 (Some 0) 266%nat 137%nat;
  Tap 333945 4 (Some 0) 266%nat 150%nat].
Lemma st_width_ff : checked st_width st_width_in.
Proof. certify_ff. Qed.
Definition st_data_in := [
  Tap 174735 166 (Some 55) 250%nat 246%nat;
  Tap 174777 166 (Some 55) 250%nat 263%nat;
  Tap 174820 166 (Some 55) 250%nat 280%nat;
  Tap 174859 166 (Some 55) 250%nat 297%nat;
  Tap 174901 166 (Some 55) 250%nat 314%nat;
  Tap 174938 166 (Some 55) 250%nat 331%nat;
  Tap 174974 166 (Some 55) 250%nat 348%nat;
  Tap 175014 166 (Some 55) 250%nat 365%nat].
Lemma st_data_ff : checked st_data st_data_in.
Proof. certify_ff. Qed.
