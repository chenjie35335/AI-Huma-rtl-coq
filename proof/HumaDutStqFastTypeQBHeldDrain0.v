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
Module StqFastTypeQBHeldDrain0.
Import ExMulMask ExMulCapture ExMulDispatch StatusBits.
Import ExMulInsert.
From Huma Require Import HumaDutResult HumaDutResultCheck.
Local Definition page_mask := Eval vm_compute in
 map (fun n=>existsb (Nat.eqb n) [8;306;309;315;329;333;339;352;355;356;357;849]%nat) (seq 0 850).
Local Lemma pin_certificate : let f:=ResultCheck.cache page_mask in
 ((((ResultCheck.atw_b f (Result.P 236944 849 972) 2 &&
  ResultCheck.atw_b f (Result.P 56656 306 220) 1) &&
  (ResultCheck.drives_b f (Result.P 56657 309 9) 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 236944) (RV.num 1) (RV.num 1)) (node 56656)) &&
  (ResultCheck.atw_b f (Result.P 56645 309 8) 1 &&
  ResultCheck.atw_b f (Result.P 56657 309 9) 1))) &&
  ((ResultCheck.atw_b f (Result.P 56671 333 391) 1 &&
  ResultCheck.atw_b f (Result.P 56677 356 153) 2) &&
  (ResultCheck.drives_b f (Result.P 56666 315 296) 1 (VExprUniOp VUniOr (join 2 1 (node 56657) (node 56645))) &&
  (ResultCheck.drives_b f (Result.P 56672 339 143) 1 (VExprBinOp VBinLAnd (node 56666) (node 56671)) &&
  ResultCheck.drives_b f (Result.P 56678 357 299) 2 (VExprBinOp VBinBAnd (join 2 1 (node 56657) (node 56645)) (node 56677)))))) &&
  (((ResultCheck.atw_b f (Result.P 56678 357 299) 2 &&
  ResultCheck.atw_b f (Result.P 56644 306 219) 1) &&
  (ResultCheck.drives_b f (Result.P 56645 309 8) 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 236944) (RV.num 0) (RV.num 0)) (node 56644)) &&
  (ResultCheck.atw_b f (Result.P 236932 849 960) 1 &&
  ResultCheck.atw_b f (Result.P 56658 8 871) 1))) &&
  ((ResultCheck.drives_b f (Result.P 56647 8 869) 1 (VExprUniOp VUniNeg (RV.resize 1 (node 236932))) &&
  (ResultCheck.drives_b f (Result.P 56670 329 382) 2 (VExprBinOp VBinBAnd (node 56665) (join 2 1 (node 56658) (node 56647))) &&
  ResultCheck.drives_b f (Result.P 56671 333 391) 1 (VExprUniOp VUniOr (node 56670)))) &&
  (ResultCheck.drives_b f (Result.P 56675 352 183) 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 53194) (RV.num 0) (RV.num 0)) (node 56672)) &&
  (ResultCheck.drives_b f (Result.P 56676 355 262) 2 (VExprBinOp VBinBAnd (node 56665) (join 2 1 (node 56675) (node 56675))) &&
  ResultCheck.drives_b f (Result.P 56677 356 153) 2 (VExprUniOp VUniNeg (RV.resize 2 (node 56676))))))))=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma pinL236944 : located 849 972 236944 2.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 236944 849 972) 2 (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pinL56656 : located 306 220 56656 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56656 306 220) 1 (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pin56657 : row_at cells 309 9 = Some (assignment 56657 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 236944) (RV.num 1) (RV.num 1)) (node 56656))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56657 309 9) 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 236944) (RV.num 1) (RV.num 1)) (node 56656)) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pinL56645 : located 309 8 56645 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56645 309 8) 1 (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinL56657 : located 309 9 56657 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56657 309 9) 1 (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinL56671 : located 333 391 56671 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56671 333 391) 1 (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pinL56677 : located 356 153 56677 2.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56677 356 153) 2 (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pin56666 : row_at cells 315 296 = Some (assignment 56666 1 (VExprUniOp VUniOr (join 2 1 (node 56657) (node 56645)))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56666 315 296) 1 (VExprUniOp VUniOr (join 2 1 (node 56657) (node 56645))) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pin56672 : row_at cells 339 143 = Some (assignment 56672 1 (VExprBinOp VBinLAnd (node 56666) (node 56671))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56672 339 143) 1 (VExprBinOp VBinLAnd (node 56666) (node 56671)) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin56678 : row_at cells 357 299 = Some (assignment 56678 2 (VExprBinOp VBinBAnd (join 2 1 (node 56657) (node 56645)) (node 56677))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56678 357 299) 2 (VExprBinOp VBinBAnd (join 2 1 (node 56657) (node 56645)) (node 56677)) (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinL56678 : located 357 299 56678 2.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56678 357 299) 2 (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pinL56644 : located 306 219 56644 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56644 306 219) 1 (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pin56645 : row_at cells 309 8 = Some (assignment 56645 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 236944) (RV.num 0) (RV.num 0)) (node 56644))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56645 309 8) 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 236944) (RV.num 0) (RV.num 0)) (node 56644)) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pinL236932 : located 849 960 236932 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 236932 849 960) 1 (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinL56658 : located 8 871 56658 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56658 8 871) 1 (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin56647 : row_at cells 8 869 = Some (assignment 56647 1 (VExprUniOp VUniNeg (RV.resize 1 (node 236932)))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56647 8 869) 1 (VExprUniOp VUniNeg (RV.resize 1 (node 236932))) (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pin56670 : row_at cells 329 382 = Some (assignment 56670 2 (VExprBinOp VBinBAnd (node 56665) (join 2 1 (node 56658) (node 56647)))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56670 329 382) 2 (VExprBinOp VBinBAnd (node 56665) (join 2 1 (node 56658) (node 56647))) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin56671 : row_at cells 333 391 = Some (assignment 56671 1 (VExprUniOp VUniOr (node 56670))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56671 333 391) 1 (VExprUniOp VUniOr (node 56670)) (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin56675 : row_at cells 352 183 = Some (assignment 56675 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 53194) (RV.num 0) (RV.num 0)) (node 56672))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56675 352 183) 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 53194) (RV.num 0) (RV.num 0)) (node 56672)) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pin56676 : row_at cells 355 262 = Some (assignment 56676 2 (VExprBinOp VBinBAnd (node 56665) (join 2 1 (node 56675) (node 56675)))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56676 355 262) 2 (VExprBinOp VBinBAnd (node 56665) (join 2 1 (node 56675) (node 56675))) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin56677 : row_at cells 356 153 = Some (assignment 56677 2 (VExprUniOp VUniNeg (RV.resize 2 (node 56676)))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56677 356 153) 2 (VExprUniOp VUniNeg (RV.resize 2 (node 56676))) (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.

Definition good st:=word st 236944=0 \/ (word st 236944=1 /\ word st 236932=0).
Lemma back : good st -> flag st 56657=false.
Proof.
 intros V.
 pose proof (proj2 (PhysicalPc.get _ _ H 236944 2 849 972 pinL236944)) as W236944.
 pose proof (tap_bit _ _ H 56656 306 220 pinL56656) as W56656. unfold PhysicalGuard.read in W56656. fold (rd d st) in W56656.
 assert (W56657:rd d st 56657=value 1 0).
 { apply (Frame.compute _ _ H 56657 1 309 9 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 236944) (RV.num 1) (RV.num 1)) (node 56656)) 0 pin56657).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W236944,W56656. destruct (flag st 56656);destruct V as [V|[V _]];rewrite V;reflexivity. }
 exact (ReadRoute.bit_value _ _ _ false W56657).
Qed.
Lemma idle : good st -> flag st 56645=false -> flag st 56672=false /\ word st 56678=0.
Proof.
 intros V F.
 pose proof (tap_bit _ _ H 56645 309 8 pinL56645) as W56645. unfold PhysicalGuard.read in W56645. fold (rd d st) in W56645.
 pose proof (tap_bit _ _ H 56657 309 9 pinL56657) as W56657. unfold PhysicalGuard.read in W56657. fold (rd d st) in W56657.
 rewrite F in W56645. rewrite (back V) in W56657.
 pose proof (tap_bit _ _ H 56671 333 391 pinL56671) as W56671. unfold PhysicalGuard.read in W56671. fold (rd d st) in W56671.
 pose proof (proj2 (PhysicalPc.get _ _ H 56677 2 356 153 pinL56677)) as W56677.
 assert (W56666:rd d st 56666=value 1 0).
 { apply (Frame.compute _ _ H 56666 1 315 296 (VExprUniOp VUniOr (join 2 1 (node 56657) (node 56645))) 0 pin56666).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56657,W56645. reflexivity. }
 assert (W56672:rd d st 56672=value 1 0).
 { apply (Frame.compute _ _ H 56672 1 339 143 (VExprBinOp VBinLAnd (node 56666) (node 56671)) 0 pin56672).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56666,W56671. destruct (flag st 56671);reflexivity. }
 assert (W56678:rd d st 56678=value 2 0).
 { apply (Frame.compute _ _ H 56678 2 357 299 (VExprBinOp VBinBAnd (join 2 1 (node 56657) (node 56645)) (node 56677)) 0 pin56678).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56657,W56645,W56677. destruct (proj1 (PhysicalPc.get _ _ H 56677 2 356 153 pinL56677)) as [P Q].
   change (word st 56677<4) in Q. assert (J:word st 56677=0 \/ word st 56677=1 \/ word st 56677=2 \/ word st 56677=3) by lia. destruct J as [->|[->|[->| ->]]];reflexivity. }
 rewrite (proj1 (typed _ _ H 357 299 56678 2 pinL56678)) in W56678.
 split;[exact (ReadRoute.bit_value _ _ _ false W56672)|]. unfold word. rewrite W56678. reflexivity.
Qed.
Lemma clear : good st -> word st 56678=0 /\ (flag st 56672=true -> word st 236944=1).
Proof.
 intros V. destruct (flag st 56645) eqn:F;[|destruct (idle V F);split;congruence].
 assert (D:word st 236944<>0).
 {
 pose proof (proj2 (PhysicalPc.get _ _ H 236944 2 849 972 pinL236944)) as W236944.
 pose proof (tap_bit _ _ H 56644 306 219 pinL56644) as W56644. unfold PhysicalGuard.read in W56644. fold (rd d st) in W56644.
 intro N. rewrite N in W236944. assert (W56645:rd d st 56645=value 1 0).
 { apply (Frame.compute _ _ H 56645 1 309 8 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 236944) (RV.num 0) (RV.num 0)) (node 56644)) 0 pin56645).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W236944,W56644. destruct (flag st 56644);reflexivity. }
   pose proof (ReadRoute.bit_value _ _ _ false W56645). congruence. }
 pose proof (back V) as B. destruct V as [V|[V R]];[contradiction|].
 pose proof (ExMul.pipe0 d st H F) as W56665.
 pose proof (tap_bit _ _ H 56645 309 8 pinL56645) as W56645. unfold PhysicalGuard.read in W56645. fold (rd d st) in W56645.
 pose proof (tap_bit _ _ H 56657 309 9 pinL56657) as W56657. unfold PhysicalGuard.read in W56657. fold (rd d st) in W56657.
 pose proof (proj2 (PhysicalPc.get _ _ H 236932 1 849 960 pinL236932)) as W236932.
 pose proof (tap_bit _ _ H 56658 8 871 pinL56658) as W56658. unfold PhysicalGuard.read in W56658. fold (rd d st) in W56658.
 rewrite F in W56645. rewrite B in W56657. rewrite R in W236932.
 assert (W56647:rd d st 56647=value 1 1).
 { apply (Frame.compute _ _ H 56647 1 8 869 (VExprUniOp VUniNeg (RV.resize 1 (node 236932))) 1 pin56647).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W236932. reflexivity. }
 assert (W56666:rd d st 56666=value 1 1).
 { apply (Frame.compute _ _ H 56666 1 315 296 (VExprUniOp VUniOr (join 2 1 (node 56657) (node 56645))) 1 pin56666).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56657,W56645. reflexivity. }
 assert (W56670:rd d st 56670=value 2 1).
 { apply (Frame.compute _ _ H 56670 2 329 382 (VExprBinOp VBinBAnd (node 56665) (join 2 1 (node 56658) (node 56647))) 1 pin56670).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56665,W56658,W56647. destruct (flag st 56658);reflexivity. }
 assert (W56671:rd d st 56671=value 1 1).
 { apply (Frame.compute _ _ H 56671 1 333 391 (VExprUniOp VUniOr (node 56670)) 1 pin56671).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56670. reflexivity. }
 assert (W56672:rd d st 56672=value 1 1).
 { apply (Frame.compute _ _ H 56672 1 339 143 (VExprBinOp VBinLAnd (node 56666) (node 56671)) 1 pin56672).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56666,W56671. reflexivity. }
 pose proof (ExMul.p0 d st H (ReadRoute.bit_value _ _ _ true W56672)) as W53194.
 assert (W56675:rd d st 56675=value 1 1).
 { apply (Frame.compute _ _ H 56675 1 352 183 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 53194) (RV.num 0) (RV.num 0)) (node 56672)) 1 pin56675).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W53194,W56672. reflexivity. }
 assert (W56676:rd d st 56676=value 2 1).
 { apply (Frame.compute _ _ H 56676 2 355 262 (VExprBinOp VBinBAnd (node 56665) (join 2 1 (node 56675) (node 56675))) 1 pin56676).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56665,W56675. reflexivity. }
 assert (W56677:rd d st 56677=value 2 2).
 { apply (Frame.compute _ _ H 56677 2 356 153 (VExprUniOp VUniNeg (RV.resize 2 (node 56676))) 2 pin56677).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56676. reflexivity. }
 assert (W56678:rd d st 56678=value 2 0).
 { apply (Frame.compute _ _ H 56678 2 357 299 (VExprBinOp VBinBAnd (join 2 1 (node 56657) (node 56645)) (node 56677)) 0 pin56678).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56657,W56645,W56677. reflexivity. }
 rewrite (proj1 (typed _ _ H 357 299 56678 2 pinL56678)) in W56678.
 split;[unfold word;rewrite W56678;reflexivity|auto].
Qed.
End Circuit.
End StqFastTypeQBHeldDrain0.
