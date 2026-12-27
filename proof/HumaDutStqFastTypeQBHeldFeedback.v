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
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExAlu HumaDutExMulProducer HumaDutExMulRetire
 HumaDutStatusBits HumaDutArbHistory HumaDutGprData HumaDutFetchLine HumaDutCsrEvent.
From Huma Require Import HumaDutExAluEnable HumaDutExAluIssue HumaDutExAluGpr HumaDutExMulPermit
 HumaDutExMulDispatch HumaDutExMulIssue HumaDutExMulMask HumaDutExAluPath3 HumaDutExAluExecute3.
From Huma Require Import HumaDutExAluDispatch0 HumaDutExAluDispatch1 HumaDutExAluDispatch2 HumaDutExAluDispatch3
 HumaDutExMulWinner HumaDutExMulResult HumaDutExMulCapture HumaDutCapture HumaDutStqWrite HumaDutArbKill HumaDutCsrIrq HumaDutExDiv HumaDutExDivWin HumaDutExMul HumaDutExMulStep HumaDutExMulInsert HumaDutExMulReady HumaDutExMulComplete HumaDutExMulAccept HumaDutExMulIdle HumaDutStqFastTypeQBHeldClass HumaDutStqFastTypeQBHeldDecode.
Module StqFastTypeQBHeldFeedback.
Import ExMulMask ExMulCapture ExMulDispatch StatusBits.
Import ExMulInsert.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.

Lemma high k x y :
 drives k 1 (la (op x) (op y)) -> atwidth x 1 -> atwidth y 1 ->
 flag st (id k)=true -> flag st (id x)=true /\ flag st (id y)=true.
Proof.
 intros A B C T. rewrite (ReadRoute.bit_value _ _ _ _
  (logical _ _ H _ _ _ _ _ A (tap_bit _ _ H _ _ _ B) (tap_bit _ _ H _ _ _ C))) in T.
 now apply andb_true_iff.
Qed.
Lemma enabled k a b c valid :
 drives k 1 (la (op a) (op b)) -> atwidth a 1 -> atwidth b 1 ->
 drives a 1 (la (op valid) (op c)) -> atwidth valid 1 -> atwidth c 1 ->
 flag st (id k)=true -> flag st (id valid)=true.
Proof.
 intros A B C D E F T. exact (proj1 (high _ _ _ D E F (proj1 (high _ _ _ A B C T)))).
Qed.
Import StqFastTypeQBHeldClass StqFastTypeQBHeldDecode ExAluEnable.
Lemma apart x : 0<=x<32 -> lane_bit 81794 x=1 -> lane_bit 16384 x=0.
Proof.
 intro B. assert (N:(Z.to_nat x<32)%nat) by lia. rewrite <- (Z2Nat.id x ltac:(lia)).
 generalize (Z.to_nat x) N. clear N. intros n Q.
 do 32 (destruct n as [|n];[vm_compute;intros;first [discriminate|reflexivity]|]).
 lia.
Qed.
Lemma distinct p t k :
 wired p -> drives t 1 (VExprBinOp VBinShr (RV.lit 32 16384)
  (VExprBinOp VBinMul (tap_expr 5 (typ p)) (RV.lit 32 1))) ->
 drives k 1 (la (op (issue p)) (op t)) -> flag st (id k)=true -> flag st (id (fire p))=false.
Proof.
 intros Q A B T. destruct (flag st (id (fire p))) eqn:F;[|reflexivity].
 destruct (alu d st H p Q F) as [I [L M]]. destruct Q as (J&E&_).
 assert (W:rd d st (id t)=value 1 (lane_bit 16384 (which st p))).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ A).
   exact (shift d st (RV.lit 32 16384) _ 16384 _ ltac:(split;[lia|reflexivity])
     (good_tap _ _ H 5 _ ltac:(lia) J)). }
 rewrite (apart _ L M) in W. pose proof (tap_bit _ _ H _ _ _ E) as R. rewrite I in R.
 rewrite (ReadRoute.bit_value _ _ _ false (logical _ _ H _ _ _ true false B R W)) in T. discriminate.
Qed.
Lemma validity x t :
 atwidth x 1 -> atwidth t 1 -> drives x 1 (ReadZero.keep 1 (op t)) ->
 rd d st 2=value 1 1 -> flag st (id x)=flag st (id t).
Proof.
 intros A B C R. apply (ReadRoute.bit_value d st).
 exact (masked_value _ _ H _ 1 _ true (Z.b2z (flag st (id t))) C ltac:(lia) ltac:(destruct (flag st (id t));cbn;lia)
 R (tap_bit _ _ H _ _ _ B)).
Qed.
Lemma split_or k x y :
 drives k 1 (VExprBinOp VBinLOr (op x) (op y)) -> atwidth x 1 -> atwidth y 1 ->
 flag st (id k)=true -> flag st (id x)=true \/ flag st (id y)=true.
Proof.
 intros A B C T. pose proof (tap_bit _ _ H _ _ _ B) as U. pose proof (tap_bit _ _ H _ _ _ C) as V.
 assert (J:PhysicalGuard.read d st (id k) (flag st (id x)||flag st (id y))).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ A).
   unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in U,V.
   rewrite U,V. destruct (flag st (id x)),(flag st (id y));reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ J) in T. now apply orb_true_iff.
Qed.
End Circuit.
Lemma captured st after x y :
 PrfEdge.timing st after -> Capture.ff 1 (direct x 1) (direct y 1) ->
 flag after (id x)=flag st (id y).
Proof.
 intros (d&a&H&_&R&J&U) C.
 pose proof (Capture.capture _ _ _ J U _ _ _ C) as X.
 change (word after (id x)=word st (id y)) in X. unfold flag. rewrite X. reflexivity.
Qed.
End StqFastTypeQBHeldFeedback.
