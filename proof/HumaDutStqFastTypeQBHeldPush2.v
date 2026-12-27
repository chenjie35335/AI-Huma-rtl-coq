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
Module StqFastTypeQBHeldPush2.
Import ExMulMask ExMulCapture ExMulDispatch StatusBits.
Import ExMulInsert.
From Huma Require Import HumaDutResult HumaDutResultCheck.
Local Definition page_mask := Eval vm_compute in
 map (fun n=>existsb (Nat.eqb n) [32;325;357;358;359;360;365;378]%nat) (seq 0 379).
Local Lemma pin_certificate : let f:=ResultCheck.cache page_mask in
 ((((ResultCheck.drives_b f (Result.P 56761 358 129) 2 (VExprBinOp VBinAdd (RV.lit 2 0) (join 2 1 (RV.lit 1 0) (VExprPriSelectConstRange (node 56760) (RV.num 0) (RV.num 0)))) &&
  ResultCheck.drives_b f (Result.P 56762 359 90) 2 (VExprBinOp VBinAdd (node 56761) (join 2 1 (RV.lit 1 0) (VExprPriSelectConstRange (node 56760) (RV.num 1) (RV.num 1))))) &&
  (ResultCheck.drives_b f (Result.P 56766 360 89) 2 (VExprBinOp VBinAdd (node 56762) (join 2 1 (RV.lit 1 0) (node 56765))) &&
  (ResultCheck.drives_b f (Result.P 56767 360 456) 1 (VExprBinOp VBinLt (node 56766) (RV.lit 2 2)) &&
  ResultCheck.drives_b f (Result.P 56774 358 131) 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 56760) (RV.num 0) (RV.num 0)) (node 56773))))) &&
  ((ResultCheck.drives_b f (Result.P 56776 360 459) 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 56760) (RV.num 1) (RV.num 1)) (node 56775)) &&
  (ResultCheck.drives_b f (Result.P 56777 360 90) 1 (VExprUniOp VUniNot (node 56762)) &&
  ResultCheck.drives_b f (Result.P 56778 360 457) 1 (VExprBinOp VBinLAnd (node 56765) (node 56777)))) &&
  (ResultCheck.drives_b f (Result.P 56784 365 124) 1 (VExprUniOp VUniOr (join 3 2 (node 56778) (join 2 1 (node 56776) (node 56774)))) &&
  (ResultCheck.drives_b f (Result.P 56787 358 132) 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 56760) (RV.num 0) (RV.num 0)) (node 56786)) &&
  ResultCheck.drives_b f (Result.P 56789 360 460) 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 56760) (RV.num 1) (RV.num 1)) (node 56788)))))) &&
  (((ResultCheck.drives_b f (Result.P 56790 360 91) 1 (VExprBinOp VBinEq (node 56762) (RV.lit 2 1)) &&
  ResultCheck.drives_b f (Result.P 56791 360 458) 1 (VExprBinOp VBinLAnd (node 56765) (node 56790))) &&
  (ResultCheck.drives_b f (Result.P 56797 365 126) 1 (VExprUniOp VUniOr (join 3 2 (node 56791) (join 2 1 (node 56789) (node 56787)))) &&
  (ResultCheck.drives_b f (Result.P 324039 378 30) 2 (VExprCond (node 2) (join 2 1 (node 56797) (node 56784)) (RV.lit 2 0)) &&
  ResultCheck.atw_b f (Result.P 56765 325 115) 1))) &&
  ((ResultCheck.atw_b f (Result.P 56773 32 403) 1 &&
  (ResultCheck.atw_b f (Result.P 56775 360 92) 1 &&
  ResultCheck.atw_b f (Result.P 56786 32 404) 1)) &&
  (ResultCheck.atw_b f (Result.P 56788 360 93) 1 &&
  (ResultCheck.atw_b f (Result.P 56760 357 300) 2 &&
  ResultCheck.atw_b f (Result.P 324039 378 30) 2)))))=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma pin56761 : row_at cells 358 129 = Some (assignment 56761 2 (VExprBinOp VBinAdd (RV.lit 2 0) (join 2 1 (RV.lit 1 0) (VExprPriSelectConstRange (node 56760) (RV.num 0) (RV.num 0))))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56761 358 129) 2 (VExprBinOp VBinAdd (RV.lit 2 0) (join 2 1 (RV.lit 1 0) (VExprPriSelectConstRange (node 56760) (RV.num 0) (RV.num 0)))) (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pin56762 : row_at cells 359 90 = Some (assignment 56762 2 (VExprBinOp VBinAdd (node 56761) (join 2 1 (RV.lit 1 0) (VExprPriSelectConstRange (node 56760) (RV.num 1) (RV.num 1))))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56762 359 90) 2 (VExprBinOp VBinAdd (node 56761) (join 2 1 (RV.lit 1 0) (VExprPriSelectConstRange (node 56760) (RV.num 1) (RV.num 1)))) (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pin56766 : row_at cells 360 89 = Some (assignment 56766 2 (VExprBinOp VBinAdd (node 56762) (join 2 1 (RV.lit 1 0) (node 56765)))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56766 360 89) 2 (VExprBinOp VBinAdd (node 56762) (join 2 1 (RV.lit 1 0) (node 56765))) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pin56767 : row_at cells 360 456 = Some (assignment 56767 1 (VExprBinOp VBinLt (node 56766) (RV.lit 2 2))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56767 360 456) 1 (VExprBinOp VBinLt (node 56766) (RV.lit 2 2)) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin56774 : row_at cells 358 131 = Some (assignment 56774 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 56760) (RV.num 0) (RV.num 0)) (node 56773))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56774 358 131) 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 56760) (RV.num 0) (RV.num 0)) (node 56773)) (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin56776 : row_at cells 360 459 = Some (assignment 56776 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 56760) (RV.num 1) (RV.num 1)) (node 56775))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56776 360 459) 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 56760) (RV.num 1) (RV.num 1)) (node 56775)) (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pin56777 : row_at cells 360 90 = Some (assignment 56777 1 (VExprUniOp VUniNot (node 56762))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56777 360 90) 1 (VExprUniOp VUniNot (node 56762)) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin56778 : row_at cells 360 457 = Some (assignment 56778 1 (VExprBinOp VBinLAnd (node 56765) (node 56777))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56778 360 457) 1 (VExprBinOp VBinLAnd (node 56765) (node 56777)) (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin56784 : row_at cells 365 124 = Some (assignment 56784 1 (VExprUniOp VUniOr (join 3 2 (node 56778) (join 2 1 (node 56776) (node 56774))))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56784 365 124) 1 (VExprUniOp VUniOr (join 3 2 (node 56778) (join 2 1 (node 56776) (node 56774)))) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pin56787 : row_at cells 358 132 = Some (assignment 56787 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 56760) (RV.num 0) (RV.num 0)) (node 56786))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56787 358 132) 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 56760) (RV.num 0) (RV.num 0)) (node 56786)) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin56789 : row_at cells 360 460 = Some (assignment 56789 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 56760) (RV.num 1) (RV.num 1)) (node 56788))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56789 360 460) 1 (VExprBinOp VBinLAnd (VExprPriSelectConstRange (node 56760) (RV.num 1) (RV.num 1)) (node 56788)) (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin56790 : row_at cells 360 91 = Some (assignment 56790 1 (VExprBinOp VBinEq (node 56762) (RV.lit 2 1))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56790 360 91) 1 (VExprBinOp VBinEq (node 56762) (RV.lit 2 1)) (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pin56791 : row_at cells 360 458 = Some (assignment 56791 1 (VExprBinOp VBinLAnd (node 56765) (node 56790))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56791 360 458) 1 (VExprBinOp VBinLAnd (node 56765) (node 56790)) (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pin56797 : row_at cells 365 126 = Some (assignment 56797 1 (VExprUniOp VUniOr (join 3 2 (node 56791) (join 2 1 (node 56789) (node 56787))))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 56797 365 126) 1 (VExprUniOp VUniOr (join 3 2 (node 56791) (join 2 1 (node 56789) (node 56787)))) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pin324039 : row_at cells 378 30 = Some (assignment 324039 2 (VExprCond (node 2) (join 2 1 (node 56797) (node 56784)) (RV.lit 2 0))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 324039 378 30) 2 (VExprCond (node 2) (join 2 1 (node 56797) (node 56784)) (RV.lit 2 0)) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinL56765 : located 325 115 56765 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56765 325 115) 1 (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinL56773 : located 32 403 56773 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56773 32 403) 1 (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pinL56775 : located 360 92 56775 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56775 360 92) 1 (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinL56786 : located 32 404 56786 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56786 32 404) 1 (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinL56788 : located 360 93 56788 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56788 360 93) 1 (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))). Qed.
Local Lemma pinL56760 : located 357 300 56760 2.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56760 357 300) 2 (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinL324039 : located 378 30 324039 2.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 324039 378 30) 2 (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.

Lemma step : rd d st 2=value 1 1 -> word st 56760=0 ->
 flag st 56767=true /\ word st 324039=Z.b2z (flag st 56765).
Proof.
 intros W2 K.
 pose proof (proj2 (PhysicalPc.get _ _ H _ _ _ _ pinL56760)) as W56760.
 rewrite K in W56760.
 pose proof (tap_bit _ _ H _ _ _ pinL56765) as W56765. unfold PhysicalGuard.read in W56765. fold (rd d st) in W56765.
 assert (W56761:rd d st 56761=value 2 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ 0 pin56761).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56760. reflexivity. }
 assert (W56762:rd d st 56762=value 2 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ 0 pin56762).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56761,W56760. reflexivity. }
 assert (W56766:rd d st 56766=value 2 (Z.b2z (flag st 56765))).
 { apply (Frame.compute _ _ H _ _ _ _ _ (Z.b2z (flag st 56765)) pin56766).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56762,W56765. destruct (flag st 56765);reflexivity. }
 assert (W56767:rd d st 56767=value 1 1).
 { apply (Frame.compute _ _ H _ _ _ _ _ 1 pin56767).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56766. destruct (flag st 56765);reflexivity. }
 pose proof (tap_bit _ _ H _ _ _ pinL56773) as W56773. unfold PhysicalGuard.read in W56773. fold (rd d st) in W56773.
 pose proof (tap_bit _ _ H _ _ _ pinL56775) as W56775. unfold PhysicalGuard.read in W56775. fold (rd d st) in W56775.
 assert (W56774:rd d st 56774=value 1 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ 0 pin56774).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56760,W56773. destruct (flag st 56773);reflexivity. }
 assert (W56776:rd d st 56776=value 1 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ 0 pin56776).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56760,W56775. destruct (flag st 56775);reflexivity. }
 assert (W56777:rd d st 56777=value 1 1).
 { apply (Frame.compute _ _ H _ _ _ _ _ 1 pin56777).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56762. reflexivity. }
 assert (W56778:rd d st 56778=value 1 (Z.b2z (flag st 56765))).
 { apply (Frame.compute _ _ H _ _ _ _ _ (Z.b2z (flag st 56765)) pin56778).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56765,W56777. destruct (flag st 56765);reflexivity. }
 assert (W56784:rd d st 56784=value 1 (Z.b2z (flag st 56765))).
 { apply (Frame.compute _ _ H _ _ _ _ _ (Z.b2z (flag st 56765)) pin56784).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56778,W56776,W56774. destruct (flag st 56765);reflexivity. }
 pose proof (tap_bit _ _ H _ _ _ pinL56786) as W56786. unfold PhysicalGuard.read in W56786. fold (rd d st) in W56786.
 pose proof (tap_bit _ _ H _ _ _ pinL56788) as W56788. unfold PhysicalGuard.read in W56788. fold (rd d st) in W56788.
 assert (W56787:rd d st 56787=value 1 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ 0 pin56787).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56760,W56786. destruct (flag st 56786);reflexivity. }
 assert (W56789:rd d st 56789=value 1 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ 0 pin56789).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56760,W56788. destruct (flag st 56788);reflexivity. }
 assert (W56790:rd d st 56790=value 1 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ 0 pin56790).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56762. reflexivity. }
 assert (W56791:rd d st 56791=value 1 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ 0 pin56791).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56765,W56790. destruct (flag st 56765);reflexivity. }
 assert (W56797:rd d st 56797=value 1 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ 0 pin56797).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56791,W56789,W56787. destruct (flag st 56765);reflexivity. }
 assert (W324039:rd d st 324039=value 2 (Z.b2z (flag st 56765))).
 { apply (Frame.compute _ _ H _ _ _ _ _ (Z.b2z (flag st 56765)) pin324039).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W2,W56797,W56784. destruct (flag st 56765);reflexivity. }
 rewrite (proj1 (typed _ _ H _ _ _ _ pinL324039)) in W324039.
 split;[exact (ReadRoute.bit_value _ _ _ true W56767)|].
 unfold word at 1. rewrite W324039. destruct (flag st 56765);reflexivity.
Qed.
End Circuit.
End StqFastTypeQBHeldPush2.
