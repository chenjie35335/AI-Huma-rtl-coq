From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutPc HumaDutStateNextMap.
From Huma Require Import HumaDutMoveTree HumaDutSpecMap HumaDutStateNextBundlePins.
Module SpecPins.
Import StateNextBundlePins.
Definition checkpoint:=Tap 219842 238 (Some 0) 268 218.
Fixpoint blocks n i :=
  match n with
  | O=>[id (SpecMap.next_pin i)]
  | S j => (blocks j (i+2^j)%nat ++ blocks j i)%list
  end.
Fixpoint tree n i :=
  match n with
  | O=>op (SpecMap.next_pin i)
  | S j => let w := 7*2^(Z.of_nat j) in join (2*w) w (tree j (i+2^j)%nat) (tree j i)
  end.
Definition normal:=join 231 224 (op (SpecMap.next_pin 32)) (tree 5 0).
Lemma restore:row_at cells 618 2=Some (assignment 281035 231
 (VExprCond (node 236994) (tap_expr 231 checkpoint) normal)).
Proof. vm_compute;reflexivity. Qed.
Lemma killed:row_at cells 619 331=Some (assignment 281036 231
 (VExprCond (node 89879) (node 367542) (node 281035))).
Proof. vm_compute;reflexivity. Qed.
Lemma flush:row_at cells 620 736=Some (assignment 281037 231
 (VExprCond (node 89879) grouped (node 281036))).
Proof. vm_compute;reflexivity. Qed.
Lemma reset:row_at cells 621 1006=Some (assignment 281034 231
 (VExprCond (node 2) (node 281037) (RV.lit 231 reset_map))).
Proof. vm_compute;reflexivity. Qed.
Lemma unused:row_at inputs 2 669=Some (RV.Eqn 367542 231 false None (RV.resize 231 (RV.lit 1 0))).
Proof. vm_compute;reflexivity. Qed.
Lemma positions i : (i<33)%nat -> atwidth (SpecMap.next_pin i) 7.
Proof.
  assert (P : StateNextMap.all (fun i => atwidth (SpecMap.next_pin i) 7) 33) by (vm_compute;repeat constructor).
  exact (StateNextMap.use_all _ _ P i).
Qed.

Lemma previous i:(i<33)%nat->atwidth (MoveTree.slot i) 7.
Proof. intro I. do 33 (destruct i;[vm_compute;repeat split;discriminate|]);lia. Qed.
End SpecPins.

