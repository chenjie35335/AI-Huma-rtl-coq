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
 HumaDutExMulWinner HumaDutExMulResult HumaDutExMulCapture HumaDutCapture HumaDutStqWrite HumaDutArbKill HumaDutCsrIrq HumaDutExDiv HumaDutExDivWin HumaDutExMul HumaDutExMulStep HumaDutExMulInsert HumaDutExMulReady HumaDutExMulComplete HumaDutExMulAccept HumaDutExMulIdle.
Module StqFastTypeQBHeldPush0.
Import ExMulMask ExMulCapture ExMulDispatch StatusBits.
Import ExMulInsert.
From Huma Require Import HumaDutResult HumaDutResultCheck.
Local Definition page_mask := Eval vm_compute in
 map (fun n=>existsb (Nat.eqb n) [32;325;357;358;359;360;365;378]%nat) (seq 0 379).
Local Lemma pin_certificate : let f:=ResultCheck.cache page_mask in
 ((((ResultCheck.drives_b f (Result.P 56679 358 125) 2 (VExprBinOp VBinAdd (RV.lit 2 0) (join 2 1 (RV.lit 1 0) (VExprPriSelectConstRange (node 56678) (RV.num 0) (RV.num 0)))) &&
  ResultCheck.drives_b f (Result.P 56680 359 86) 2 (VExprBinOp VBinAdd (node 56679) (join 2 1 (RV.lit 1 0) (VExprPriSelectConstRange (node 56678) (RV.num 1) (RV.num 1))))) &&
  (ResultCheck.drives_b f (Result.P 56684 360 84) 2 (VExprBinOp VBinAdd (node 56680) (join 2 1 (RV.lit 1 0) (node 56683))) &&
  (ResultCheck.drives_b f (Result.P 56685 360 451) 1 (VExprBinOp VBinLt (node 56684) (RV.lit 2 2)) &&
  ResultCheck.drives_b f (Result.P 56689 358 127) 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 56678) (RV.num 0) (RV.num 0)) (node 56773))))) &&
  ((ResultCheck.drives_b f (Result.P 56691 360 454) 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 56678) (RV.num 1) (RV.num 1)) (node 56690)) &&
  (ResultCheck.drives_b f (Result.P 56692 360 85) 1 (VExprUniOp VUniNot (node 56680)) &&
  ResultCheck.drives_b f (Result.P 56694 360 452) 1 (VExprBinOp VBinLAnd (node 56683) (node 56692)))) &&
  (ResultCheck.drives_b f (Result.P 56700 365 116) 1 (VExprUniOp VUniOr (join 3 2 (node 56694) (join 2 1 (node 56691) (node 56689)))) &&
  (ResultCheck.drives_b f (Result.P 56701 358 128) 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 56678) (RV.num 0) (RV.num 0)) (node 56786)) &&
  ResultCheck.drives_b f (Result.P 56704 360 455) 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 56678) (RV.num 1) (RV.num 1)) (node 56702)))))) &&
  (((ResultCheck.drives_b f (Result.P 56705 360 86) 1 (VExprBinOp VBinEq (node 56680) (RV.lit 2 1)) &&
  ResultCheck.drives_b f (Result.P 56706 360 453) 1 (VExprBinOp VBinLAnd (node 56683) (node 56705))) &&
  (ResultCheck.drives_b f (Result.P 56712 365 118) 1 (VExprUniOp VUniOr (join 3 2 (node 56706) (join 2 1 (node 56704) (node 56701)))) &&
  (ResultCheck.drives_b f (Result.P 324379 378 25) 2 (VExprCond (node 2) (join 2 1 (node 56712) (node 56700)) (RV.lit 2 0)) &&
  ResultCheck.atw_b f (Result.P 56683 325 113) 1))) &&
  ((ResultCheck.atw_b f (Result.P 56773 32 403) 1 &&
  (ResultCheck.atw_b f (Result.P 56690 360 87) 1 &&
  ResultCheck.atw_b f (Result.P 56786 32 404) 1)) &&
  (ResultCheck.atw_b f (Result.P 56702 360 88) 1 &&
  (ResultCheck.atw_b f (Result.P 56678 357 299) 2 &&
  ResultCheck.atw_b f (Result.P 324379 378 25) 2)))))=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma pin56679 : row_at cells 358 125 = Some (assignment 56679 2 (VExprBinOp VBinAdd (RV.lit 2 0) (join 2 1 (RV.lit 1 0) (VExprPriSelectConstRange (node 56678) (RV.num 0) (RV.num 0))))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56679 358 125) 2 (VExprBinOp VBinAdd (RV.lit 2 0) (join 2 1 (RV.lit 1 0) (VExprPriSelectConstRange (node 56678) (RV.num 0) (RV.num 0)))) (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pin56680 : row_at cells 359 86 = Some (assignment 56680 2 (VExprBinOp VBinAdd (node 56679) (join 2 1 (RV.lit 1 0) (VExprPriSelectConstRange (node 56678) (RV.num 1) (RV.num 1))))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56680 359 86) 2 (VExprBinOp VBinAdd (node 56679) (join 2 1 (RV.lit 1 0) (VExprPriSelectConstRange (node 56678) (RV.num 1) (RV.num 1)))) (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pin56684 : row_at cells 360 84 = Some (assignment 56684 2 (VExprBinOp VBinAdd (node 56680) (join 2 1 (RV.lit 1 0) (node 56683)))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56684 360 84) 2 (VExprBinOp VBinAdd (node 56680) (join 2 1 (RV.lit 1 0) (node 56683))) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pin56685 : row_at cells 360 451 = Some (assignment 56685 1 (VExprBinOp VBinLt (node 56684) (RV.lit 2 2))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56685 360 451) 1 (VExprBinOp VBinLt (node 56684) (RV.lit 2 2)) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin56689 : row_at cells 358 127 = Some (assignment 56689 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 56678) (RV.num 0) (RV.num 0)) (node 56773))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56689 358 127) 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 56678) (RV.num 0) (RV.num 0)) (node 56773)) (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin56691 : row_at cells 360 454 = Some (assignment 56691 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 56678) (RV.num 1) (RV.num 1)) (node 56690))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56691 360 454) 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 56678) (RV.num 1) (RV.num 1)) (node 56690)) (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pin56692 : row_at cells 360 85 = Some (assignment 56692 1 (VExprUniOp VUniNot (node 56680))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56692 360 85) 1 (VExprUniOp VUniNot (node 56680)) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin56694 : row_at cells 360 452 = Some (assignment 56694 1 (VExprBinOp VBinLAnd (node 56683) (node 56692))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56694 360 452) 1 (VExprBinOp VBinLAnd (node 56683) (node 56692)) (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin56700 : row_at cells 365 116 = Some (assignment 56700 1 (VExprUniOp VUniOr (join 3 2 (node 56694) (join 2 1 (node 56691) (node 56689))))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56700 365 116) 1 (VExprUniOp VUniOr (join 3 2 (node 56694) (join 2 1 (node 56691) (node 56689)))) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pin56701 : row_at cells 358 128 = Some (assignment 56701 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 56678) (RV.num 0) (RV.num 0)) (node 56786))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56701 358 128) 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 56678) (RV.num 0) (RV.num 0)) (node 56786)) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin56704 : row_at cells 360 455 = Some (assignment 56704 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 56678) (RV.num 1) (RV.num 1)) (node 56702))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56704 360 455) 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 56678) (RV.num 1) (RV.num 1)) (node 56702)) (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin56705 : row_at cells 360 86 = Some (assignment 56705 1 (VExprBinOp VBinEq (node 56680) (RV.lit 2 1))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56705 360 86) 1 (VExprBinOp VBinEq (node 56680) (RV.lit 2 1)) (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pin56706 : row_at cells 360 453 = Some (assignment 56706 1 (VExprBinOp VBinLAnd (node 56683) (node 56705))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56706 360 453) 1 (VExprBinOp VBinLAnd (node 56683) (node 56705)) (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pin56712 : row_at cells 365 118 = Some (assignment 56712 1 (VExprUniOp VUniOr (join 3 2 (node 56706) (join 2 1 (node 56704) (node 56701))))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56712 365 118) 1 (VExprUniOp VUniOr (join 3 2 (node 56706) (join 2 1 (node 56704) (node 56701)))) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pin324379 : row_at cells 378 25 = Some (assignment 324379 2 (VExprCond (node 2) (join 2 1 (node 56712) (node 56700)) (RV.lit 2 0))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 324379 378 25) 2 (VExprCond (node 2) (join 2 1 (node 56712) (node 56700)) (RV.lit 2 0)) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinL56683 : located 325 113 56683 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56683 325 113) 1 (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinL56773 : located 32 403 56773 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56773 32 403) 1 (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pinL56690 : located 360 87 56690 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56690 360 87) 1 (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinL56786 : located 32 404 56786 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56786 32 404) 1 (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinL56702 : located 360 88 56702 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56702 360 88) 1 (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pinL56678 : located 357 299 56678 2.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56678 357 299) 2 (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinL324379 : located 378 25 324379 2.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 324379 378 25) 2 (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.

Lemma step : rd d st 2=value 1 1 -> word st 56678=0 ->
 flag st 56685=true /\ word st 324379=Z.b2z (flag st 56683).
Proof.
 intros W2 K.
 pose proof (proj2 (PhysicalPc.get _ _ H _ _ _ _ pinL56678)) as W56678.
 rewrite K in W56678.
 pose proof (tap_bit _ _ H _ _ _ pinL56683) as W56683. unfold PhysicalGuard.read in W56683. fold (rd d st) in W56683.
 assert (W56679:rd d st 56679=value 2 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ 0 pin56679).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56678. reflexivity. }
 assert (W56680:rd d st 56680=value 2 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ 0 pin56680).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56679,W56678. reflexivity. }
 assert (W56684:rd d st 56684=value 2 (Z.b2z (flag st 56683))).
 { apply (Frame.compute _ _ H _ _ _ _ _ (Z.b2z (flag st 56683)) pin56684).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56680,W56683. destruct (flag st 56683);reflexivity. }
 assert (W56685:rd d st 56685=value 1 1).
 { apply (Frame.compute _ _ H _ _ _ _ _ 1 pin56685).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56684. destruct (flag st 56683);reflexivity. }
 pose proof (tap_bit _ _ H _ _ _ pinL56773) as W56773. unfold PhysicalGuard.read in W56773. fold (rd d st) in W56773.
 pose proof (tap_bit _ _ H _ _ _ pinL56690) as W56690. unfold PhysicalGuard.read in W56690. fold (rd d st) in W56690.
 assert (W56689:rd d st 56689=value 1 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ 0 pin56689).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56678,W56773. destruct (flag st 56773);reflexivity. }
 assert (W56691:rd d st 56691=value 1 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ 0 pin56691).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56678,W56690. destruct (flag st 56690);reflexivity. }
 assert (W56692:rd d st 56692=value 1 1).
 { apply (Frame.compute _ _ H _ _ _ _ _ 1 pin56692).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56680. reflexivity. }
 assert (W56694:rd d st 56694=value 1 (Z.b2z (flag st 56683))).
 { apply (Frame.compute _ _ H _ _ _ _ _ (Z.b2z (flag st 56683)) pin56694).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56683,W56692. destruct (flag st 56683);reflexivity. }
 assert (W56700:rd d st 56700=value 1 (Z.b2z (flag st 56683))).
 { apply (Frame.compute _ _ H _ _ _ _ _ (Z.b2z (flag st 56683)) pin56700).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56694,W56691,W56689. destruct (flag st 56683);reflexivity. }
 pose proof (tap_bit _ _ H _ _ _ pinL56786) as W56786. unfold PhysicalGuard.read in W56786. fold (rd d st) in W56786.
 pose proof (tap_bit _ _ H _ _ _ pinL56702) as W56702. unfold PhysicalGuard.read in W56702. fold (rd d st) in W56702.
 assert (W56701:rd d st 56701=value 1 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ 0 pin56701).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56678,W56786. destruct (flag st 56786);reflexivity. }
 assert (W56704:rd d st 56704=value 1 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ 0 pin56704).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56678,W56702. destruct (flag st 56702);reflexivity. }
 assert (W56705:rd d st 56705=value 1 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ 0 pin56705).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56680. reflexivity. }
 assert (W56706:rd d st 56706=value 1 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ 0 pin56706).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56683,W56705. destruct (flag st 56683);reflexivity. }
 assert (W56712:rd d st 56712=value 1 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ 0 pin56712).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56706,W56704,W56701. destruct (flag st 56683);reflexivity. }
 assert (W324379:rd d st 324379=value 2 (Z.b2z (flag st 56683))).
 { apply (Frame.compute _ _ H _ _ _ _ _ (Z.b2z (flag st 56683)) pin324379).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W2,W56712,W56700. destruct (flag st 56683);reflexivity. }
 rewrite (proj1 (typed _ _ H _ _ _ _ pinL324379)) in W324379.
 split;[exact (ReadRoute.bit_value _ _ _ true W56685)|].
 unfold word at 1. rewrite W324379. destruct (flag st 56683);reflexivity.
Qed.
End Circuit.
End StqFastTypeQBHeldPush0.
