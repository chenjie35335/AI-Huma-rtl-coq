From Coq Require Import List ZArith.
From Huma Require Import HumaDutBus HumaDutCapture HumaDutSlotsBank0 HumaDutSlotsBank1
  HumaDutSlotsBank2 HumaDutSlotsBank3 HumaDutSlotsBank4.
Import ListNotations Bus Capture.
Local Open Scope Z_scope.
Definition instruction_in := [
  Tap 173659 32 None 250%nat 247%nat;
  Tap 173673 32 None 250%nat 264%nat;
  Tap 173686 32 None 250%nat 281%nat;
  Tap 173700 32 None 250%nat 298%nat;
  Tap 173714 32 None 250%nat 315%nat;
  Tap 173728 32 None 250%nat 332%nat;
  Tap 173742 32 None 250%nat 349%nat;
  Tap 173755 32 None 250%nat 366%nat].
Lemma instruction_ff : checked instruction instruction_in.
Proof. certify_ff. Qed.
Definition pc_in := [
  Tap 130260 32 None 267%nat 632%nat;
  Tap 130379 32 None 267%nat 640%nat;
  Tap 130488 32 None 267%nat 648%nat;
  Tap 130648 32 None 267%nat 656%nat;
  Tap 130764 32 None 267%nat 664%nat;
  Tap 130857 32 None 267%nat 672%nat;
  Tap 131016 32 None 267%nat 680%nat;
  Tap 131167 32 None 267%nat 688%nat].
Lemma pc_ff : checked pc pc_in.
Proof. certify_ff. Qed.
Definition nextpc_in := [
  Tap 173663 32 None 384%nat 212%nat;
  Tap 173677 32 None 384%nat 214%nat;
  Tap 173691 32 None 384%nat 216%nat;
  Tap 173705 32 None 384%nat 218%nat;
  Tap 173719 32 None 384%nat 220%nat;
  Tap 173732 32 None 384%nat 222%nat;
  Tap 173746 32 None 384%nat 224%nat;
  Tap 173759 32 None 384%nat 226%nat].
Lemma nextpc_ff : checked nextpc nextpc_in.
Proof. certify_ff. Qed.
