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
 HumaDutExMulWinner HumaDutExMulResult HumaDutExMulCapture HumaDutCapture HumaDutStqWrite HumaDutArbKill HumaDutCsrIrq HumaDutExDiv HumaDutExDivWin HumaDutExMul .
Module StqFastTypeQBHeldDecode.
Import ExMulMask ExMulCapture ExMulDispatch StatusBits.

Import ExAluEnable.
Definition compare p i:=if i=?0 then VExprUniOp VUniNot (tap_expr 5 (typ p))
 else VExprBinOp VBinEq (tap_expr 5 (typ p)) (RV.lit 5 i).
Definition which st p:=pick st 5 (typ p).
Lemma decode d st p i l :
 observed d st -> wired p -> 0<=i<32 -> drives l 1 (compare p i) ->
 ev d st (op l)=value 1 (Z.b2z (which st p=?i)).
Proof.
 intros H [A _] Y V. destruct (good_tap _ _ H 5 _ ltac:(lia) A) as [B C].
 apply (Frame.compute _ _ H _ _ _ _ _ _ V).
 unfold compare,which. destruct (i=?0) eqn:E.
 - apply Z.eqb_eq in E. subst i.
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite C.
   change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (pick st 5 (typ p) mod 2^5 =? 0)))) =
      value 1 (Z.b2z (pick st 5 (typ p) =? 0))).
   rewrite (Z.mod_small _ _ B). destruct (pick st 5 (typ p)=?0);reflexivity.
 - unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite C.
   change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (pick st 5 (typ p) mod 2^5 =? i mod 2^5)))) =
      value 1 (Z.b2z (pick st 5 (typ p) =? i))).
   change (0<=i<2^5) in Y. rewrite (Z.mod_small _ _ B),(Z.mod_small _ _ Y). destruct (pick st 5 (typ p)=?i);reflexivity.
Qed.
Definition pin (l:list link) i:=nth i l (L 0 0 0).
Definition choices p l:=forall i,(i<17)%nat -> drives (pin l i) 1 (compare p (Z.of_nat i)).
Definition hot x:= (parts (Z.b2z (x=?16)) (parts (parts (parts (parts (Z.b2z (x=?15)) (Z.b2z (x=?14)) 1 1) (parts (Z.b2z (x=?13)) (Z.b2z (x=?12)) 1 1) 2 2) (parts (parts (Z.b2z (x=?11)) (Z.b2z (x=?10)) 1 1) (parts (Z.b2z (x=?9)) (Z.b2z (x=?8)) 1 1) 2 2) 4 4) (parts (parts (parts (Z.b2z (x=?7)) (Z.b2z (x=?6)) 1 1) (parts (Z.b2z (x=?5)) (Z.b2z (x=?4)) 1 1) 2 2) (parts (parts (Z.b2z (x=?3)) (Z.b2z (x=?2)) 1 1) (parts (Z.b2z (x=?1)) (Z.b2z (x=?0)) 1 1) 2 2) 4 4) 8 8) 1 16).
Definition vector l:= (join 17 16 (op (pin l 16)) (join 16 8 (join 8 4 (join 4 2 (join 2 1 (op (pin l 15)) (op (pin l 14))) (join 2 1 (op (pin l 13)) (op (pin l 12)))) (join 4 2 (join 2 1 (op (pin l 11)) (op (pin l 10))) (join 2 1 (op (pin l 9)) (op (pin l 8))))) (join 8 4 (join 4 2 (join 2 1 (op (pin l 7)) (op (pin l 6))) (join 2 1 (op (pin l 5)) (op (pin l 4)))) (join 4 2 (join 2 1 (op (pin l 3)) (op (pin l 2))) (join 2 1 (op (pin l 1)) (op (pin l 0))))))).

Lemma hot_ok d st p l : observed d st -> wired p -> choices p l ->
 ev d st (vector l)=value 17 (hot (which st p)).
Proof.
 intros H P C.
 pose proof (decode _ _ _ 16 _ H P ltac:(lia) (C 16%nat ltac:(lia))) as N16_1.
 pose proof (decode _ _ _ 15 _ H P ltac:(lia) (C 15%nat ltac:(lia))) as N15_1.
 pose proof (decode _ _ _ 14 _ H P ltac:(lia) (C 14%nat ltac:(lia))) as N14_1.
 pose proof (join_value d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) N15_1 N14_1) as N14_2.
 pose proof (decode _ _ _ 13 _ H P ltac:(lia) (C 13%nat ltac:(lia))) as N13_1.
 pose proof (decode _ _ _ 12 _ H P ltac:(lia) (C 12%nat ltac:(lia))) as N12_1.
 pose proof (join_value d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) N13_1 N12_1) as N12_2.
 pose proof (join_value d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia) N14_2 N12_2) as N12_4.
 pose proof (decode _ _ _ 11 _ H P ltac:(lia) (C 11%nat ltac:(lia))) as N11_1.
 pose proof (decode _ _ _ 10 _ H P ltac:(lia) (C 10%nat ltac:(lia))) as N10_1.
 pose proof (join_value d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) N11_1 N10_1) as N10_2.
 pose proof (decode _ _ _ 9 _ H P ltac:(lia) (C 9%nat ltac:(lia))) as N9_1.
 pose proof (decode _ _ _ 8 _ H P ltac:(lia) (C 8%nat ltac:(lia))) as N8_1.
 pose proof (join_value d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) N9_1 N8_1) as N8_2.
 pose proof (join_value d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia) N10_2 N8_2) as N8_4.
 pose proof (join_value d st 4 4 _ _ _ _ ltac:(lia) ltac:(lia) N12_4 N8_4) as N8_8.
 pose proof (decode _ _ _ 7 _ H P ltac:(lia) (C 7%nat ltac:(lia))) as N7_1.
 pose proof (decode _ _ _ 6 _ H P ltac:(lia) (C 6%nat ltac:(lia))) as N6_1.
 pose proof (join_value d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) N7_1 N6_1) as N6_2.
 pose proof (decode _ _ _ 5 _ H P ltac:(lia) (C 5%nat ltac:(lia))) as N5_1.
 pose proof (decode _ _ _ 4 _ H P ltac:(lia) (C 4%nat ltac:(lia))) as N4_1.
 pose proof (join_value d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) N5_1 N4_1) as N4_2.
 pose proof (join_value d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia) N6_2 N4_2) as N4_4.
 pose proof (decode _ _ _ 3 _ H P ltac:(lia) (C 3%nat ltac:(lia))) as N3_1.
 pose proof (decode _ _ _ 2 _ H P ltac:(lia) (C 2%nat ltac:(lia))) as N2_1.
 pose proof (join_value d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) N3_1 N2_1) as N2_2.
 pose proof (decode _ _ _ 1 _ H P ltac:(lia) (C 1%nat ltac:(lia))) as N1_1.
 pose proof (decode _ _ _ 0 _ H P ltac:(lia) (C 0%nat ltac:(lia))) as N0_1.
 pose proof (join_value d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) N1_1 N0_1) as N0_2.
 pose proof (join_value d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia) N2_2 N0_2) as N0_4.
 pose proof (join_value d st 4 4 _ _ _ _ ltac:(lia) ltac:(lia) N4_4 N0_4) as N0_8.
 pose proof (join_value d st 8 8 _ _ _ _ ltac:(lia) ltac:(lia) N8_8 N0_8) as N0_16.
 pose proof (join_value d st 1 16 _ _ _ _ ltac:(lia) ltac:(lia) N16_1 N0_16) as N0_17.
 exact N0_17.
Qed.
End StqFastTypeQBHeldDecode.
