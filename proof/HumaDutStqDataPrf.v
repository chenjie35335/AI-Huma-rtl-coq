From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutStqDataSource HumaDutStqDataStage HumaDutStqDataReg
  HumaDutPrfPort HumaDutPrfBank.
Import StqDataStage.
Module StqDataPrf.
Record bank := Bank { core:port; ind:pin; allowed:pin; raw:pin; middle:pin; out:pin;
  fill1:pin; fill2:pin; iszero:pin }.
Definition bank0 := Bank p0 (Pin 44849 250 107) (Pin 44850 251 1) (Pin 44851 251 2)
  (Pin 44852 265 20) (Pin 44853 267 591) (Pin 362246 0 84) (Pin 362247 0 85) (Pin 51119 250 189).
Definition bank1 := Bank p1 (Pin 44854 269 464) (Pin 44855 270 342) (Pin 44856 270 343)
  (Pin 44857 277 21) (Pin 44858 278 628) (Pin 362248 0 86) (Pin 362249 0 87) (Pin 51316 269 546).
Definition bank2 := Bank p2 (Pin 44859 286 426) (Pin 44860 287 387) (Pin 44861 288 0)
  (Pin 44862 294 24) (Pin 44863 296 55) (Pin 362250 0 88) (Pin 362251 0 89) (Pin 51510 287 80).
Definition source b := read_field (uop (core b)) 165 144.
Definition tagno st b := pick st 7 (source b).
Definition invert e := VExprUniOp VUniNeg (RV.resize 8 (join 8 7 (RV.lit 1 0) e)).
Definition input_pin p := input_at (id p) (pg p) (ix p).
Definition verified b :=
  proper 7 (source b) /\
  drives (iszero b) 1 (VExprUniOp VUniNot (tap_expr 7 (source b))) /\
  drives (ind b) 8 (invert (tap_expr 7 (source b))) /\
  drives (allowed b) 1 (PrfPort.legal_index (id (ind b))) /\
  drives (raw b) 32 (PrfBank.shift (id (ind b))) /\
  drives (middle b) 32 (VExprCond (ref (allowed b)) (ref (raw b)) (ref (fill1 b))) /\
  drives (out b) 32 (VExprCond (PrfPort.high (id (ind b))) (ref (middle b)) (ref (fill2 b))) /\
  input_pin (fill1 b) /\ input_pin (fill2 b).
Lemma checked : verified bank0 /\ verified bank1 /\ verified bank2.
Proof. vm_compute. repeat constructor;discriminate. Qed.
Section Read.
Variables d st : State.
Hypothesis H : observed d st.
Hypothesis U : routed d st.
Lemma decode e a :
  good d st 7 e a ->
  ev d st (RV.resize 8 (invert e)) = value 8 (255-a) /\
  ev d st (RV.resize 1 (VExprUniOp VUniNot e)) = value 1 (Z.b2z (a =? 0)).
Proof.
  intros [A R]. change (0 <= a < 128) in A.
  unfold ev,invert,join,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite R.
  assert (K : a = Z.of_nat (Z.to_nat a)) by lia.
  assert (N : (Z.to_nat a < 128)%nat) by lia.
  rewrite K. remember (Z.to_nat a) as i. do 128 (destruct i; [split;reflexivity|]). lia.
Qed.
Lemma access b : verified b ->
  PhysicalGuard.read d st (id (iszero b)) (tagno st b =? 0) /\
  good d st 32 (ref (out b)) (PrfBank.read st (tagno st b)).
Proof.
  intros (P & Z & I & C & X & M & Y & T & F).
  pose proof (good_tap _ _ H 7 _ ltac:(lia) P) as W.
  destruct (decode _ _ W) as [J N].
  split;[exact (compute _ _ H _ _ _ _ _ _ Z N)|].
  pose proof (compute _ _ H _ _ _ _ _ _ I J) as Ind.
  destruct (PrfPort.controls _ _ _ _ (proj1 W) Ind) as [Q [G L]].
  pose proof (compute _ _ H _ _ _ _ _ _ C L) as K.
  destruct (PrfBank.access _ _ H _ _ (proj1 W) Q) as [V S].
  pose proof (compute _ _ H _ _ _ _ _ _ X S) as Raw.
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ M ltac:(lia) V K Raw (U _ _ _ T)) as Mid.
  exact (conj V (mux_value _ _ H _ _ _ _ _ _ _ _ Y ltac:(lia) V G Mid (U _ _ _ F))).
Qed.
End Read.
End StqDataPrf.
