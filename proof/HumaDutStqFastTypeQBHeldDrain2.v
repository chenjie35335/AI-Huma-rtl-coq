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
Module StqFastTypeQBHeldDrain2.
Import ExMulMask ExMulCapture ExMulDispatch StatusBits.
Import ExMulInsert.
From Huma Require Import HumaDutResult HumaDutResultCheck.
Local Definition page_mask := Eval vm_compute in
 map (fun n=>existsb (Nat.eqb n) [8;306;309;315;329;333;339;352;355;356;357;849]%nat) (seq 0 850).
Local Lemma pin_certificate : let f:=ResultCheck.cache page_mask in
 ((((ResultCheck.atw_b f (Result.P 236957 849 985) 2 &&
  ResultCheck.atw_b f (Result.P 56740 306 222) 1) &&
  (ResultCheck.drives_b f (Result.P 56741 309 11) 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 236957) (RV.num 1) (RV.num 1)) (node 56740)) &&
  (ResultCheck.atw_b f (Result.P 56729 309 10) 1 &&
  ResultCheck.atw_b f (Result.P 56741 309 11) 1))) &&
  ((ResultCheck.atw_b f (Result.P 56755 333 393) 1 &&
  ResultCheck.atw_b f (Result.P 56759 356 156) 2) &&
  (ResultCheck.drives_b f (Result.P 56749 315 299) 1 (VExprUniOp VUniOr (join 2 1 (node 56741) (node 56729))) &&
  (ResultCheck.drives_b f (Result.P 56756 339 154) 1 (VExprBinOp VBinLAnd (node 56749) (node 56755)) &&
  ResultCheck.drives_b f (Result.P 56760 357 300) 2 (VExprBinOp VBinBAnd (join 2 1 (node 56741) (node 56729)) (node 56759)))))) &&
  (((ResultCheck.atw_b f (Result.P 56760 357 300) 2 &&
  ResultCheck.atw_b f (Result.P 56728 306 221) 1) &&
  (ResultCheck.drives_b f (Result.P 56729 309 10) 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 236957) (RV.num 0) (RV.num 0)) (node 56728)) &&
  (ResultCheck.atw_b f (Result.P 236945 849 973) 1 &&
  ResultCheck.atw_b f (Result.P 56742 8 875) 1))) &&
  ((ResultCheck.drives_b f (Result.P 56730 8 873) 1 (VExprUniOp VUniNeg (RV.resize 1 (node 236945))) &&
  (ResultCheck.drives_b f (Result.P 56754 329 385) 2 (VExprBinOp VBinBAnd (node 56748) (join 2 1 (node 56742) (node 56730))) &&
  ResultCheck.drives_b f (Result.P 56755 333 393) 1 (VExprUniOp VUniOr (node 56754)))) &&
  (ResultCheck.drives_b f (Result.P 56757 352 186) 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 53214) (RV.num 0) (RV.num 0)) (node 56756)) &&
  (ResultCheck.drives_b f (Result.P 56758 355 265) 2 (VExprBinOp VBinBAnd (node 56748) (join 2 1 (node 56757) (node 56757))) &&
  ResultCheck.drives_b f (Result.P 56759 356 156) 2 (VExprUniOp VUniNeg (RV.resize 2 (node 56758))))))))=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma pinL236957 : located 849 985 236957 2.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 236957 849 985) 2 (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pinL56740 : located 306 222 56740 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56740 306 222) 1 (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pin56741 : row_at cells 309 11 = Some (assignment 56741 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 236957) (RV.num 1) (RV.num 1)) (node 56740))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56741 309 11) 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 236957) (RV.num 1) (RV.num 1)) (node 56740)) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pinL56729 : located 309 10 56729 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56729 309 10) 1 (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinL56741 : located 309 11 56741 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56741 309 11) 1 (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinL56755 : located 333 393 56755 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56755 333 393) 1 (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pinL56759 : located 356 156 56759 2.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56759 356 156) 2 (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pin56749 : row_at cells 315 299 = Some (assignment 56749 1 (VExprUniOp VUniOr (join 2 1 (node 56741) (node 56729)))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56749 315 299) 1 (VExprUniOp VUniOr (join 2 1 (node 56741) (node 56729))) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pin56756 : row_at cells 339 154 = Some (assignment 56756 1 (VExprBinOp VBinLAnd (node 56749) (node 56755))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56756 339 154) 1 (VExprBinOp VBinLAnd (node 56749) (node 56755)) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin56760 : row_at cells 357 300 = Some (assignment 56760 2 (VExprBinOp VBinBAnd (join 2 1 (node 56741) (node 56729)) (node 56759))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56760 357 300) 2 (VExprBinOp VBinBAnd (join 2 1 (node 56741) (node 56729)) (node 56759)) (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinL56760 : located 357 300 56760 2.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56760 357 300) 2 (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pinL56728 : located 306 221 56728 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56728 306 221) 1 (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pin56729 : row_at cells 309 10 = Some (assignment 56729 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 236957) (RV.num 0) (RV.num 0)) (node 56728))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56729 309 10) 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 236957) (RV.num 0) (RV.num 0)) (node 56728)) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pinL236945 : located 849 973 236945 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 236945 849 973) 1 (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinL56742 : located 8 875 56742 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56742 8 875) 1 (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin56730 : row_at cells 8 873 = Some (assignment 56730 1 (VExprUniOp VUniNeg (RV.resize 1 (node 236945)))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56730 8 873) 1 (VExprUniOp VUniNeg (RV.resize 1 (node 236945))) (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pin56754 : row_at cells 329 385 = Some (assignment 56754 2 (VExprBinOp VBinBAnd (node 56748) (join 2 1 (node 56742) (node 56730)))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56754 329 385) 2 (VExprBinOp VBinBAnd (node 56748) (join 2 1 (node 56742) (node 56730))) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin56755 : row_at cells 333 393 = Some (assignment 56755 1 (VExprUniOp VUniOr (node 56754))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56755 333 393) 1 (VExprUniOp VUniOr (node 56754)) (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin56757 : row_at cells 352 186 = Some (assignment 56757 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 53214) (RV.num 0) (RV.num 0)) (node 56756))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56757 352 186) 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 53214) (RV.num 0) (RV.num 0)) (node 56756)) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pin56758 : row_at cells 355 265 = Some (assignment 56758 2 (VExprBinOp VBinBAnd (node 56748) (join 2 1 (node 56757) (node 56757)))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56758 355 265) 2 (VExprBinOp VBinBAnd (node 56748) (join 2 1 (node 56757) (node 56757))) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin56759 : row_at cells 356 156 = Some (assignment 56759 2 (VExprUniOp VUniNeg (RV.resize 2 (node 56758)))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56759 356 156) 2 (VExprUniOp VUniNeg (RV.resize 2 (node 56758))) (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.

Definition good st:=word st 236957=0 \/ (word st 236957=1 /\ word st 236945=0).
Lemma back : good st -> flag st 56741=false.
Proof.
 intros V.
 pose proof (proj2 (PhysicalPc.get _ _ H 236957 2 849 985 pinL236957)) as W236957.
 pose proof (tap_bit _ _ H 56740 306 222 pinL56740) as W56740. unfold PhysicalGuard.read in W56740. fold (rd d st) in W56740.
 assert (W56741:rd d st 56741=value 1 0).
 { apply (Frame.compute _ _ H 56741 1 309 11 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 236957) (RV.num 1) (RV.num 1)) (node 56740)) 0 pin56741).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W236957,W56740. destruct (flag st 56740);destruct V as [V|[V _]];rewrite V;reflexivity. }
 exact (ReadRoute.bit_value _ _ _ false W56741).
Qed.
Lemma idle : good st -> flag st 56729=false -> flag st 56756=false /\ word st 56760=0.
Proof.
 intros V F.
 pose proof (tap_bit _ _ H 56729 309 10 pinL56729) as W56729. unfold PhysicalGuard.read in W56729. fold (rd d st) in W56729.
 pose proof (tap_bit _ _ H 56741 309 11 pinL56741) as W56741. unfold PhysicalGuard.read in W56741. fold (rd d st) in W56741.
 rewrite F in W56729. rewrite (back V) in W56741.
 pose proof (tap_bit _ _ H 56755 333 393 pinL56755) as W56755. unfold PhysicalGuard.read in W56755. fold (rd d st) in W56755.
 pose proof (proj2 (PhysicalPc.get _ _ H 56759 2 356 156 pinL56759)) as W56759.
 assert (W56749:rd d st 56749=value 1 0).
 { apply (Frame.compute _ _ H 56749 1 315 299 (VExprUniOp VUniOr (join 2 1 (node 56741) (node 56729))) 0 pin56749).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56741,W56729. reflexivity. }
 assert (W56756:rd d st 56756=value 1 0).
 { apply (Frame.compute _ _ H 56756 1 339 154 (VExprBinOp VBinLAnd (node 56749) (node 56755)) 0 pin56756).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56749,W56755. destruct (flag st 56755);reflexivity. }
 assert (W56760:rd d st 56760=value 2 0).
 { apply (Frame.compute _ _ H 56760 2 357 300 (VExprBinOp VBinBAnd (join 2 1 (node 56741) (node 56729)) (node 56759)) 0 pin56760).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56741,W56729,W56759. destruct (proj1 (PhysicalPc.get _ _ H 56759 2 356 156 pinL56759)) as [P Q].
   change (word st 56759<4) in Q. assert (J:word st 56759=0 \/ word st 56759=1 \/ word st 56759=2 \/ word st 56759=3) by lia. destruct J as [->|[->|[->| ->]]];reflexivity. }
 rewrite (proj1 (typed _ _ H 357 300 56760 2 pinL56760)) in W56760.
 split;[exact (ReadRoute.bit_value _ _ _ false W56756)|]. unfold word. rewrite W56760. reflexivity.
Qed.
Lemma clear : good st -> word st 56760=0 /\ (flag st 56756=true -> word st 236957=1).
Proof.
 intros V. destruct (flag st 56729) eqn:F;[|destruct (idle V F);split;congruence].
 assert (D:word st 236957<>0).
 {
 pose proof (proj2 (PhysicalPc.get _ _ H 236957 2 849 985 pinL236957)) as W236957.
 pose proof (tap_bit _ _ H 56728 306 221 pinL56728) as W56728. unfold PhysicalGuard.read in W56728. fold (rd d st) in W56728.
 intro N. rewrite N in W236957. assert (W56729:rd d st 56729=value 1 0).
 { apply (Frame.compute _ _ H 56729 1 309 10 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 236957) (RV.num 0) (RV.num 0)) (node 56728)) 0 pin56729).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W236957,W56728. destruct (flag st 56728);reflexivity. }
   pose proof (ReadRoute.bit_value _ _ _ false W56729). congruence. }
 pose proof (back V) as B. destruct V as [V|[V R]];[contradiction|].
 pose proof (ExMul.pipe2 d st H F) as W56748.
 pose proof (tap_bit _ _ H 56729 309 10 pinL56729) as W56729. unfold PhysicalGuard.read in W56729. fold (rd d st) in W56729.
 pose proof (tap_bit _ _ H 56741 309 11 pinL56741) as W56741. unfold PhysicalGuard.read in W56741. fold (rd d st) in W56741.
 pose proof (proj2 (PhysicalPc.get _ _ H 236945 1 849 973 pinL236945)) as W236945.
 pose proof (tap_bit _ _ H 56742 8 875 pinL56742) as W56742. unfold PhysicalGuard.read in W56742. fold (rd d st) in W56742.
 rewrite F in W56729. rewrite B in W56741. rewrite R in W236945.
 assert (W56730:rd d st 56730=value 1 1).
 { apply (Frame.compute _ _ H 56730 1 8 873 (VExprUniOp VUniNeg (RV.resize 1 (node 236945))) 1 pin56730).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W236945. reflexivity. }
 assert (W56749:rd d st 56749=value 1 1).
 { apply (Frame.compute _ _ H 56749 1 315 299 (VExprUniOp VUniOr (join 2 1 (node 56741) (node 56729))) 1 pin56749).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56741,W56729. reflexivity. }
 assert (W56754:rd d st 56754=value 2 1).
 { apply (Frame.compute _ _ H 56754 2 329 385 (VExprBinOp VBinBAnd (node 56748) (join 2 1 (node 56742) (node 56730))) 1 pin56754).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56748,W56742,W56730. destruct (flag st 56742);reflexivity. }
 assert (W56755:rd d st 56755=value 1 1).
 { apply (Frame.compute _ _ H 56755 1 333 393 (VExprUniOp VUniOr (node 56754)) 1 pin56755).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56754. reflexivity. }
 assert (W56756:rd d st 56756=value 1 1).
 { apply (Frame.compute _ _ H 56756 1 339 154 (VExprBinOp VBinLAnd (node 56749) (node 56755)) 1 pin56756).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56749,W56755. reflexivity. }
 pose proof (ExMul.p2 d st H (ReadRoute.bit_value _ _ _ true W56756)) as W53214.
 assert (W56757:rd d st 56757=value 1 1).
 { apply (Frame.compute _ _ H 56757 1 352 186 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 53214) (RV.num 0) (RV.num 0)) (node 56756)) 1 pin56757).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W53214,W56756. reflexivity. }
 assert (W56758:rd d st 56758=value 2 1).
 { apply (Frame.compute _ _ H 56758 2 355 265 (VExprBinOp VBinBAnd (node 56748) (join 2 1 (node 56757) (node 56757))) 1 pin56758).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56748,W56757. reflexivity. }
 assert (W56759:rd d st 56759=value 2 2).
 { apply (Frame.compute _ _ H 56759 2 356 156 (VExprUniOp VUniNeg (RV.resize 2 (node 56758))) 2 pin56759).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56758. reflexivity. }
 assert (W56760:rd d st 56760=value 2 0).
 { apply (Frame.compute _ _ H 56760 2 357 300 (VExprBinOp VBinBAnd (join 2 1 (node 56741) (node 56729)) (node 56759)) 0 pin56760).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56741,W56729,W56759. reflexivity. }
 rewrite (proj1 (typed _ _ H 357 300 56760 2 pinL56760)) in W56760.
 split;[unfold word;rewrite W56760;reflexivity|auto].
Qed.
End Circuit.
End StqFastTypeQBHeldDrain2.
