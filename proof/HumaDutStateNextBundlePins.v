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
Module StateNextBundlePins.
Import StateNextRat.
Definition tag_pin (i:nat) := L (nth i
 [212208;212248;212287;212326;212365;212405;212445;212483;212522;212561;212600;
  212641;212681;212722;212759;212795;212836;212875;212915;212955;212996;213035;
  213075;213113;213152;213193;213235;213274;213314;213354;213396;213438;213478] 0)
 357 (330+i).
Fixpoint blocks n i :=
  match n with
  | O=>[id (tag_pin i)]
  | S j => (blocks j (i+2^j)%nat ++ blocks j i)%list
  end.
Fixpoint tree n i :=
  match n with
  | O=>op (tag_pin i)
  | S j => let w := 7*2^(Z.of_nat j) in join (2*w) w (tree j (i+2^j)%nat) (tree j i)
  end.
Definition reset_map := 869297396212104304927379659880697948208470945313667325117035647631488.
Definition grouped := join 231 224 (op (tag_pin 32)) (tree 5 0).
Lemma circuit : row_at cells 358 352 = Some (assignment 281032 231
  (VExprCond (node 2) grouped (RV.lit 231 reset_map))).
Proof. vm_compute;reflexivity. Qed.
Lemma positions i : (i<33)%nat -> atwidth (tag_pin i) 7.
Proof.
  assert (P : StateNextMap.all (fun i => atwidth (tag_pin i) 7) 33) by (vm_compute;repeat constructor).
  exact (StateNextMap.use_all _ _ P i).
Qed.

End StateNextBundlePins.
