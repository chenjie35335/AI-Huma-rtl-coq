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
 HumaDutExMulWinner HumaDutExMulResult HumaDutExMulCapture HumaDutCapture HumaDutStqWrite HumaDutArbKill HumaDutCsrIrq HumaDutExDiv HumaDutExDivWin HumaDutExMul HumaDutExMulStep HumaDutExMulInsert HumaDutExMulReady HumaDutExMulComplete HumaDutExMulAccept HumaDutExMulIdle HumaDutStqFastTypeQBHeldFeedback HumaDutExAluArb.
Module StqFastTypeQBHeldCarry2.
Import ExMulMask ExMulCapture ExMulDispatch StatusBits.
Import ExMulInsert.
From Huma Require Import HumaDutResult HumaDutResultCheck.
Local Definition page_mask := Eval vm_compute in
 map (fun n=>existsb (Nat.eqb n) [110;288;295;296;352;355;356;360;365;378;509;511;513;849]%nat) (seq 0 850).
Local Lemma pin_certificate : let f:=ResultCheck.cache page_mask in
 (((((ResultCheck.drives_b f (Result.P 52851 356 154) 1 (VExprBinOp VBinLAnd (node 52840) (node 52850)) &&
  ResultCheck.atw_b f (Result.P 52840 296 98) 1) &&
  (ResultCheck.atw_b f (Result.P 52850 355 263) 1 &&
  ResultCheck.atw_b f (Result.P 329580 513 622) 1)) &&
  ((ResultCheck.atw_b f (Result.P 52831 511 553) 1 &&
  ResultCheck.drives_b f (Result.P 329580 513 622) 1 (ReadZero.keep 1 (node 52831))) &&
  (ResultCheck.drives_b f (Result.P 52831 511 553) 1 (VExprBinOp VBinLOr (node 52830) (node 52828)) &&
  ResultCheck.atw_b f (Result.P 52830 378 26) 1))) &&
  (((ResultCheck.atw_b f (Result.P 52828 509 1070) 1 &&
  ResultCheck.atw_b f (Result.P 329575 513 623) 1) &&
  (ResultCheck.atw_b f (Result.P 52852 511 554) 1 &&
  ResultCheck.drives_b f (Result.P 329575 513 623) 1 (ReadZero.keep 1 (node 52852)))) &&
  ((ResultCheck.drives_b f (Result.P 52852 511 554) 1 (VExprBinOp VBinLOr (node 52851) (node 52849)) &&
  ResultCheck.atw_b f (Result.P 52851 356 154) 1) &&
  (ResultCheck.atw_b f (Result.P 52849 509 1071) 1 &&
  ResultCheck.drives_b f (Result.P 52825 296 97) 1 (VExprBinOp VBinLAnd (node 52822) (node 52824)))))) &&
  ((((ResultCheck.atw_b f (Result.P 52822 295 41) 1 &&
  ResultCheck.atw_b f (Result.P 52824 110 379) 1) &&
  (ResultCheck.drives_b f (Result.P 52822 295 41) 1 (VExprBinOp VBinLAnd (node 236789) (node 53168)) &&
  ResultCheck.atw_b f (Result.P 236789 849 817) 1)) &&
  ((ResultCheck.atw_b f (Result.P 53168 288 67) 1 &&
  ResultCheck.drives_b f (Result.P 52840 296 98) 1 (VExprBinOp VBinLAnd (node 52837) (node 52839))) &&
  (ResultCheck.atw_b f (Result.P 52837 295 42) 1 &&
  ResultCheck.atw_b f (Result.P 52839 110 380) 1))) &&
  (((ResultCheck.drives_b f (Result.P 52837 295 42) 1 (VExprBinOp VBinLAnd (node 236818) (node 53168)) &&
  ResultCheck.atw_b f (Result.P 236818 849 846) 1) &&
  (ResultCheck.drives_b f (Result.P 53311 352 185) 1 (VExprBinOp VBinLOr (node 53312) (VExprPriSelectConstRange (node 53214) (RV.num 1) (RV.num 1))) &&
  ResultCheck.drives_b f (Result.P 52850 355 263) 1 (VExprUniOp VUniNot (node 53311)))) &&
  ((ResultCheck.drives_b f (Result.P 52829 365 119) 1 (VExprUniOp VUniNot (node 56767)) &&
  ResultCheck.drives_b f (Result.P 52830 378 26) 1 (VExprBinOp VBinLAnd (node 52825) (node 52829))) &&
  (ResultCheck.atw_b f (Result.P 53312 296 944) 1 &&
  (ResultCheck.atw_b f (Result.P 56767 360 456) 1 &&
  ResultCheck.atw_b f (Result.P 52825 296 97) 1))))))=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma pinD52851 : row_at cells 356 154 = Some (assignment 52851 1 (VExprBinOp VBinLAnd (node 52840) (node 52850))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 52851 356 154) 1 (VExprBinOp VBinLAnd (node 52840) (node 52850)) (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW52840 : located 296 98 52840 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 52840 296 98) 1 (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW52850 : located 355 263 52850 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 52850 355 263) 1 (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW329580 : located 513 622 329580 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 329580 513 622) 1 (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW52831 : located 511 553 52831 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 52831 511 553) 1 (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinD329580 : row_at cells 513 622 = Some (assignment 329580 1 (ReadZero.keep 1 (node 52831))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 329580 513 622) 1 (ReadZero.keep 1 (node 52831)) (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinD52831 : row_at cells 511 553 = Some (assignment 52831 1 (VExprBinOp VBinLOr (node 52830) (node 52828))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 52831 511 553) 1 (VExprBinOp VBinLOr (node 52830) (node 52828)) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW52830 : located 378 26 52830 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 52830 378 26) 1 (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW52828 : located 509 1070 52828 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 52828 509 1070) 1 (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW329575 : located 513 623 329575 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 329575 513 623) 1 (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW52852 : located 511 554 52852 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 52852 511 554) 1 (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinD329575 : row_at cells 513 623 = Some (assignment 329575 1 (ReadZero.keep 1 (node 52852))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 329575 513 623) 1 (ReadZero.keep 1 (node 52852)) (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinD52852 : row_at cells 511 554 = Some (assignment 52852 1 (VExprBinOp VBinLOr (node 52851) (node 52849))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 52852 511 554) 1 (VExprBinOp VBinLOr (node 52851) (node 52849)) (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW52851 : located 356 154 52851 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 52851 356 154) 1 (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW52849 : located 509 1071 52849 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 52849 509 1071) 1 (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinD52825 : row_at cells 296 97 = Some (assignment 52825 1 (VExprBinOp VBinLAnd (node 52822) (node 52824))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 52825 296 97) 1 (VExprBinOp VBinLAnd (node 52822) (node 52824)) (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW52822 : located 295 41 52822 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 52822 295 41) 1 (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW52824 : located 110 379 52824 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 52824 110 379) 1 (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinD52822 : row_at cells 295 41 = Some (assignment 52822 1 (VExprBinOp VBinLAnd (node 236789) (node 53168))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 52822 295 41) 1 (VExprBinOp VBinLAnd (node 236789) (node 53168)) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW236789 : located 849 817 236789 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 236789 849 817) 1 (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW53168 : located 288 67 53168 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 53168 288 67) 1 (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinD52840 : row_at cells 296 98 = Some (assignment 52840 1 (VExprBinOp VBinLAnd (node 52837) (node 52839))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 52840 296 98) 1 (VExprBinOp VBinLAnd (node 52837) (node 52839)) (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW52837 : located 295 42 52837 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 52837 295 42) 1 (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW52839 : located 110 380 52839 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 52839 110 380) 1 (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinD52837 : row_at cells 295 42 = Some (assignment 52837 1 (VExprBinOp VBinLAnd (node 236818) (node 53168))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 52837 295 42) 1 (VExprBinOp VBinLAnd (node 236818) (node 53168)) (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW236818 : located 849 846 236818 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 236818 849 846) 1 (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin53311 : row_at cells 352 185 = Some (assignment 53311 1 (VExprBinOp VBinLOr (node 53312) (VExprPriSelectConstRange (node 53214) (RV.num 1) (RV.num 1)))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 53311 352 185) 1 (VExprBinOp VBinLOr (node 53312) (VExprPriSelectConstRange (node 53214) (RV.num 1) (RV.num 1))) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin52850 : row_at cells 355 263 = Some (assignment 52850 1 (VExprUniOp VUniNot (node 53311))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 52850 355 263) 1 (VExprUniOp VUniNot (node 53311)) (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin52829 : row_at cells 365 119 = Some (assignment 52829 1 (VExprUniOp VUniNot (node 56767))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 52829 365 119) 1 (VExprUniOp VUniNot (node 56767)) (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin52830 : row_at cells 378 26 = Some (assignment 52830 1 (VExprBinOp VBinLAnd (node 52825) (node 52829))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 52830 378 26) 1 (VExprBinOp VBinLAnd (node 52825) (node 52829)) (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinL53312 : located 296 944 53312 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 53312 296 944) 1 (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinL56767 : located 360 456 56767 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56767 360 456) 1 (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))))). Qed.
Local Lemma pinL52825 : located 296 97 52825 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 52825 296 97) 1 (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))))). Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.

Import StqFastTypeQBHeldFeedback.
Lemma held : flag st 52851=true -> flag st 52840=true /\ flag st 56756=true.
Proof.
 intro T. destruct (high _ _ H (ReadZero.L 52851 356 154) (ReadZero.L 52840 296 98) (ReadZero.L 52850 355 263) pinD52851 pinW52840 pinW52850 T) as [A B].
 change (flag st 52840=true) in A. change (flag st 52850=true) in B.
 split;[exact A|]. destruct (flag st 56756) eqn:F;[reflexivity|].

  destruct (ExAluArb.grant _ _ H (L 52840 296 98) (L 56756 339 154) (L 53211 343 4) (L 53213 346 53) (L 53214 348 232) (L 53215 343 5)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;repeat constructor)
    ltac:(vm_compute;reflexivity) A F) as [W53214 _]. cbn [id] in W53214.
 pose proof (tap_bit _ _ H _ _ _ pinL53312) as W53312. unfold PhysicalGuard.read in W53312. fold (rd d st) in W53312.
 assert (W53311:rd d st 53311=value 1 1).
 { apply (Frame.compute _ _ H _ _ _ _ _ 1 pin53311).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W53312,W53214. destruct (flag st 53312);reflexivity. }
 assert (W52850:rd d st 52850=value 1 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ 0 pin52850).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W53311. reflexivity. }
 pose proof (ReadRoute.bit_value _ _ _ false W52850). congruence.
Qed.
Lemma issued : rd d st 2=value 1 1 -> flag st 56767=true ->
 flag st 329580=true -> flag st 329575=true -> flag st 52840=true /\ flag st 56756=true.
Proof.
 intros R Q M A.
 pose proof (tap_bit _ _ H _ _ _ pinL56767) as W56767. unfold PhysicalGuard.read in W56767. fold (rd d st) in W56767.
 pose proof (tap_bit _ _ H _ _ _ pinL52825) as W52825. unfold PhysicalGuard.read in W52825. fold (rd d st) in W52825.
 rewrite Q in W56767.
 assert (W52829:rd d st 52829=value 1 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ 0 pin52829).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56767. reflexivity. }
 assert (W52830:rd d st 52830=value 1 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ 0 pin52830).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W52825,W52829. destruct (flag st 52825);reflexivity. }
 change (flag st (id (ReadZero.L 329580 513 622))=true) in M.
 rewrite (validity d st H (ReadZero.L 329580 513 622) (ReadZero.L 52831 511 553) pinW329580 pinW52831 pinD329580 R) in M.
 destruct (split_or d st H (ReadZero.L 52831 511 553) (ReadZero.L 52830 378 26) (ReadZero.L 52828 509 1070) pinD52831 pinW52830 pinW52828 M) as [PM|IM].
 { change (flag st 52830=true) in PM. pose proof (ReadRoute.bit_value _ _ _ false W52830). congruence. }
 change (flag st (id (ReadZero.L 329575 513 623))=true) in A.
 rewrite (validity d st H (ReadZero.L 329575 513 623) (ReadZero.L 52852 511 554) pinW329575 pinW52852 pinD329575 R) in A.
 destruct (split_or d st H (ReadZero.L 52852 511 554) (ReadZero.L 52851 356 154) (ReadZero.L 52849 509 1071) pinD52852 pinW52851 pinW52849 A) as [PA|IA].
 - exact (held PA).
 - pose proof (distinct d st H ExAluDispatch2.port (ReadZero.L 52827 442 289) (ReadZero.L 52828 509 1070) ExAluDispatch2.connection
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) IM) as D. change (flag st 52849=false) in D. change (flag st 52849=true) in IA. congruence.
Qed.
End Circuit.
Lemma carry st after : PrfEdge.timing st after -> flag st 56767=true ->
 flag after 52825=true -> flag after 52840=true -> (exists a,observed a after) ->
 flag st 52840=true /\ flag st 56756=true.
Proof.
 intros T Q M A [a O].
 pose proof (StqFastTypeQBHeldFeedback.enabled a after O (ReadZero.L 52825 296 97) (ReadZero.L 52822 295 41) (ReadZero.L 52824 110 379) (ReadZero.L 53168 288 67) (ReadZero.L 236789 849 817) pinD52825 pinW52822 pinW52824 pinD52822 pinW236789 pinW53168 M) as EM.
 rewrite (StqFastTypeQBHeldFeedback.captured _ _ (ReadZero.L 236789 849 817) (ReadZero.L 329580 513 622) T ltac:(vm_compute;repeat constructor;discriminate)) in EM.
 pose proof (StqFastTypeQBHeldFeedback.enabled a after O (ReadZero.L 52840 296 98) (ReadZero.L 52837 295 42) (ReadZero.L 52839 110 380) (ReadZero.L 53168 288 67) (ReadZero.L 236818 849 846) pinD52840 pinW52837 pinW52839 pinD52837 pinW236818 pinW53168 A) as EA.
 rewrite (StqFastTypeQBHeldFeedback.captured _ _ (ReadZero.L 236818 849 846) (ReadZero.L 329575 513 623) T ltac:(vm_compute;repeat constructor;discriminate)) in EA.
 destruct T as (d&j&H&_&R&_). exact (issued _ _ H R Q EM EA).
Qed.
End StqFastTypeQBHeldCarry2.
