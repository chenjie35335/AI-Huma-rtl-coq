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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutExLoadBank.
Module ExLoadPort.
Import Select.
Record port := Port {
  addr : link; index7 : link; allowed : link; shifted : link;
  inner : link; outer : link; fill1 : link; fill2 : link }.
Definition index_expr r :=
  VExprUniOp VUniNeg (RV.resize 7 (join 7 6 (RV.lit 1 0) (node r))).
Definition legal_index k :=
  VExprBinOp VBinGe (sign (node k)) (sign (RV.lit 7 64)).
Definition high k := VExprPriSelectConstRange (node k) (RV.num 6) (RV.num 6).
Definition filler l := input_at (id l) (ReadZero.page l) (idx l).
Definition wired c :=
  drives (index7 c) 7 (index_expr (id (addr c))) /\
  drives (allowed c) 1 (legal_index (id (index7 c))) /\
  drives (shifted c) 32 (ExLoadBank.shift (id (index7 c))) /\
  drives (inner c) 32 (VExprCond (op (allowed c)) (op (shifted c)) (op (fill1 c))) /\
  drives (outer c) 32 (VExprCond (high (id (index7 c))) (op (inner c)) (op (fill2 c))) /\
  filler (fill1 c) /\ filler (fill2 c).
Section Frame.
Variables d st : State.
Hypothesis H : observed d st.
(* Complementing a zero-extended tag places it in signed [-64,-1].
   Both guard muxes select the queue bank for all 64 legal indices. *)
Lemma decode r a : 0 <= a < 64 -> rd d st r = value 6 a ->
  ev d st (RV.resize 7 (index_expr r)) = value 7 (127-a) /\
  ev d st (RV.resize 1 (VExprUniOp VUniNot (node r))) = value 1 (Z.b2z (a =? 0)).
Proof.
  intros A R. unfold ev,index_expr,join,RV.resize,RV.cast,node.
  cbn [evalExpr sfbits]. unfold rd in R. rewrite R.
  assert (K : a = Z.of_nat (Z.to_nat a)) by lia.
  assert (N : (Z.to_nat a < 64)%nat) by lia.
  rewrite K. remember (Z.to_nat a) as i. do 64 (destruct i; [split;reflexivity|]). lia.
Qed.
Lemma controls k a : 0 <= a < 64 -> rd d st k = value 7 (127-a) ->
  ev d st (low k 6) = value 6 (63-a) /\
  ev d st (high k) = value 1 1 /\
  ev d st (RV.resize 1 (legal_index k)) = value 1 1.
Proof.
  intros A R. unfold ev,low,high,legal_index,sign,RV.resize,RV.cast,node.
  cbn [evalExpr]. unfold rd in R. rewrite R.
  assert (K : a = Z.of_nat (Z.to_nat a)) by lia.
  assert (N : (Z.to_nat a < 64)%nat) by lia.
  rewrite K. remember (Z.to_nat a) as i. do 64 (destruct i; [repeat split|]). lia.
Qed.
Lemma access c a : wired c -> routed d st ->
  0 <= a < 64 -> rd d st (id (addr c)) = value 6 a ->
  word st (id (outer c)) = ExLoadBank.read st a.
Proof.
  intros (I & C & X & M & Y & T & F) U A R.
  destruct (decode _ _ A R) as [J N].
  pose proof (compute _ _ H _ _ _ _ _ _ I J) as Ind.
  destruct (controls _ _ A Ind) as [Q [G L]].
  pose proof (compute _ _ H _ _ _ _ _ _ C L) as K.
  destruct (ExLoadBank.access _ _ H _ _ A Q) as [V S].
  pose proof (compute _ _ H _ _ _ _ _ _ X S) as Raw.
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ M ltac:(lia) V K Raw (U _ _ _ T)) as Mid.
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ Y ltac:(lia) V G Mid (U _ _ _ F)) as Result.
  exact (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ Y) Result).
Qed.
End Frame.
End ExLoadPort.
