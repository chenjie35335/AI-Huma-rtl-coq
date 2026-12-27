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
From Huma Require Import HumaDutReadZero HumaDutPrfBank HumaDutLoadCore.
Module PrfPort.
Import Bus ReadZero Select.
Record port := Port {
  tag : link; iszero : link; index8 : link; allowed : link;
  shifted : link; inner : link; outer : link; data : link; fill1 : link; fill2 : link }.
Definition index_expr r :=
  VExprUniOp VUniNeg (RV.resize 8 (join 8 7 (RV.lit 1 0) (node r))).
Definition legal_index k :=
  VExprBinOp VBinGe (sign (node k)) (sign (RV.lit 8 128)).
Definition high k := VExprPriSelectConstRange (node k) (RV.num 7) (RV.num 7).
Definition filler l := input_at (id l) (ReadZero.page l) (idx l).
Definition wired c :=
  drives (iszero c) 1 (VExprUniOp VUniNot (op (tag c))) /\
  drives (index8 c) 8 (index_expr (id (tag c))) /\
  drives (allowed c) 1 (legal_index (id (index8 c))) /\
  drives (shifted c) 32 (PrfBank.shift (id (index8 c))) /\
  drives (inner c) 32 (VExprCond (op (allowed c)) (op (shifted c)) (op (fill1 c))) /\
  drives (outer c) 32 (VExprCond (high (id (index8 c))) (op (inner c)) (op (fill2 c))) /\
  drives (data c) 32 (VExprCond (op (iszero c)) (RV.lit 32 0) (op (outer c))) /\
  filler (fill1 c) /\ filler (fill2 c).
Section Frame.
Variables d st : State.
Hypothesis H : observed d st.
(* Complementing a zero-extended tag places it in signed [-128,-1].
   Both guard muxes select the physical bank for all 128 legal tags. *)
Lemma decode r a : 0 <= a < 128 -> rd d st r = value 7 a ->
  ev d st (RV.resize 8 (index_expr r)) = value 8 (255-a) /\
  ev d st (RV.resize 1 (VExprUniOp VUniNot (node r))) = value 1 (Z.b2z (a =? 0)).
Proof.
  intros A R. unfold ev,index_expr,join,RV.resize,RV.cast,node.
  cbn [evalExpr sfbits]. unfold rd in R. rewrite R.
  assert (K : a = Z.of_nat (Z.to_nat a)) by lia.
  assert (N : (Z.to_nat a < 128)%nat) by lia.
  rewrite K. remember (Z.to_nat a) as i. do 128 (destruct i; [split;reflexivity|]). lia.
Qed.
Lemma controls k a : 0 <= a < 128 -> rd d st k = value 8 (255-a) ->
  ev d st (low k 7) = value 7 (127-a) /\
  ev d st (high k) = value 1 1 /\
  ev d st (RV.resize 1 (legal_index k)) = value 1 1.
Proof.
  intros A R. unfold ev,low,high,legal_index,sign,RV.resize,RV.cast,node.
  cbn [evalExpr]. unfold rd in R. rewrite R.
  assert (K : a = Z.of_nat (Z.to_nat a)) by lia.
  assert (N : (Z.to_nat a < 128)%nat) by lia.
  rewrite K. remember (Z.to_nat a) as i. do 128 (destruct i; [repeat split|]). lia.
Qed.
Lemma access c a : wired c -> routed d st ->
  0 <= a < 128 -> rd d st (id (tag c)) = value 7 a ->
  word st (id (data c)) = PrfBank.architectural st a.
Proof.
  intros (Z0 & I & C & X & M & Y & D & T & F) U A R.
  destruct (decode _ _ A R) as [J N].
  pose proof (compute _ _ H _ _ _ _ _ _ Z0 N) as Zero.
  pose proof (compute _ _ H _ _ _ _ _ _ I J) as Ind.
  destruct (controls _ _ A Ind) as [Q [G L]].
  pose proof (compute _ _ H _ _ _ _ _ _ C L) as K.
  destruct (PrfBank.access _ _ H _ _ A Q) as [V S].
  pose proof (compute _ _ H _ _ _ _ _ _ X S) as Raw.
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ M ltac:(lia) V K Raw (U _ _ _ T)) as Mid.
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ Y ltac:(lia) V G Mid (U _ _ _ F)) as Result.
  pose proof (LoadLogic.mux _ _ H _ _ _ 32 _ _ _ (a =? 0) 0 _ D
    ltac:(lia) Zero ltac:(split;[lia|reflexivity]) (conj V Result)) as B.
  destruct B as [_ E]. change (rd d st (id (data c)) = value 32 (PrfBank.architectural st a)) in E.
  rewrite (read_eq d st (id (data c)) (proj1 (lookup _ _ H _ _ _ D))) in E.
  unfold word at 1. rewrite E. reflexivity.
Qed.
End Frame.
End PrfPort.
