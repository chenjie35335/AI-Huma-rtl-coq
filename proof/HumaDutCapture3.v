From Coq Require Import List ZArith.
From Huma Require Import HumaDutBus HumaDutCapture HumaDutSlotsBank0 HumaDutSlotsBank1
  HumaDutSlotsBank2 HumaDutSlotsBank3 HumaDutSlotsBank4.
Import ListNotations Bus Capture.
Local Open Scope Z_scope.
Definition ld_en_in := [
  Tap 177057 1 None 302%nat 843%nat;
  Tap 177069 1 None 302%nat 844%nat;
  Tap 177081 1 None 302%nat 845%nat;
  Tap 177092 1 None 302%nat 846%nat;
  Tap 177103 1 None 302%nat 847%nat;
  Tap 177114 1 None 302%nat 848%nat;
  Tap 177125 1 None 302%nat 849%nat;
  Tap 177138 1 None 302%nat 850%nat].
Lemma ld_en_ff : checked ld_en ld_en_in.
Proof. certify_ff. Qed.
Definition ld_addr_in := [
  Tap 177054 104 (Some 38) 250%nat 248%nat;
  Tap 177066 104 (Some 38) 250%nat 265%nat;
  Tap 177078 104 (Some 38) 250%nat 282%nat;
  Tap 177088 104 (Some 38) 250%nat 299%nat;
  Tap 177100 104 (Some 38) 250%nat 316%nat;
  Tap 177111 104 (Some 38) 250%nat 333%nat;
  Tap 177122 104 (Some 38) 250%nat 350%nat;
  Tap 177134 104 (Some 38) 250%nat 367%nat].
Lemma ld_addr_ff : checked ld_addr ld_addr_in.
Proof. certify_ff. Qed.
Definition ld_width_in := [
  Tap 177054 104 (Some 0) 250%nat 248%nat;
  Tap 177066 104 (Some 0) 250%nat 265%nat;
  Tap 177078 104 (Some 0) 250%nat 282%nat;
  Tap 177088 104 (Some 0) 250%nat 299%nat;
  Tap 177100 104 (Some 0) 250%nat 316%nat;
  Tap 177111 104 (Some 0) 250%nat 333%nat;
  Tap 177122 104 (Some 0) 250%nat 350%nat;
  Tap 177134 104 (Some 0) 250%nat 367%nat].
Lemma ld_width_ff : checked ld_width ld_width_in.
Proof. certify_ff. Qed.
Definition ld_data_in := [
  Tap 177054 104 (Some 6) 250%nat 248%nat;
  Tap 177066 104 (Some 6) 250%nat 265%nat;
  Tap 177078 104 (Some 6) 250%nat 282%nat;
  Tap 177088 104 (Some 6) 250%nat 299%nat;
  Tap 177100 104 (Some 6) 250%nat 316%nat;
  Tap 177111 104 (Some 6) 250%nat 333%nat;
  Tap 177122 104 (Some 6) 250%nat 350%nat;
  Tap 177134 104 (Some 6) 250%nat 367%nat].
Lemma ld_data_ff : checked ld_data ld_data_in.
Proof. certify_ff. Qed.
