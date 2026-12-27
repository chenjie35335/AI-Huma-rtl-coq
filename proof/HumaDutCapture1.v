From Coq Require Import List ZArith.
From Huma Require Import HumaDutBus HumaDutCapture HumaDutSlotsBank0 HumaDutSlotsBank1
  HumaDutSlotsBank2 HumaDutSlotsBank3 HumaDutSlotsBank4.
Import ListNotations Bus Capture.
Local Open Scope Z_scope.
Definition wen_in := [
  Tap 359841 1 None 325%nat 204%nat;
  Tap 359838 1 None 325%nat 205%nat;
  Tap 359834 1 None 325%nat 206%nat;
  Tap 359825 1 None 325%nat 207%nat;
  Tap 359822 1 None 325%nat 208%nat;
  Tap 359818 1 None 325%nat 209%nat;
  Tap 359809 1 None 325%nat 210%nat;
  Tap 359806 1 None 325%nat 211%nat].
Lemma wen_ff : checked wen wen_in.
Proof. certify_ff. Qed.
Definition rd_addr_in := [
  Tap 359840 5 None 218%nat 686%nat;
  Tap 359837 5 None 219%nat 70%nat;
  Tap 359833 5 None 219%nat 475%nat;
  Tap 359824 5 None 219%nat 882%nat;
  Tap 359821 5 None 220%nat 305%nat;
  Tap 359817 5 None 220%nat 716%nat;
  Tap 359808 5 None 221%nat 153%nat;
  Tap 359804 5 None 221%nat 570%nat].
Lemma rd_addr_ff : checked rd_addr rd_addr_in.
Proof. certify_ff. Qed.
