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
Module StqFastTypeQBHeldCarry0.
Import ExMulMask ExMulCapture ExMulDispatch StatusBits.
Import ExMulInsert.
From Huma Require Import HumaDutResult HumaDutResultCheck.
Local Definition page_mask := Eval vm_compute in
 map (fun n=>existsb (Nat.eqb n) [110;288;295;296;352;355;356;360;365;378;509;511;513;849]%nat) (seq 0 850).
Local Lemma pin_certificate : let f:=ResultCheck.cache page_mask in
 (((((ResultCheck.drives_b f (Result.P 52758 356 149) 1 (VExprBinOp VBinLAnd (node 52753) (node 52757)) &&
  ResultCheck.atw_b f (Result.P 52753 296 93) 1) &&
  (ResultCheck.atw_b f (Result.P 52757 355 258) 1 &&
  ResultCheck.atw_b f (Result.P 329610 513 550) 1)) &&
  ((ResultCheck.atw_b f (Result.P 52744 511 479) 1 &&
  ResultCheck.drives_b f (Result.P 329610 513 550) 1 (ReadZero.keep 1 (node 52744))) &&
  (ResultCheck.drives_b f (Result.P 52744 511 479) 1 (VExprBinOp VBinLOr (node 52743) (node 52741)) &&
  ResultCheck.atw_b f (Result.P 52743 378 21) 1))) &&
  (((ResultCheck.atw_b f (Result.P 52741 509 439) 1 &&
  ResultCheck.atw_b f (Result.P 329605 513 551) 1) &&
  (ResultCheck.atw_b f (Result.P 52759 511 480) 1 &&
  ResultCheck.drives_b f (Result.P 329605 513 551) 1 (ReadZero.keep 1 (node 52759)))) &&
  ((ResultCheck.drives_b f (Result.P 52759 511 480) 1 (VExprBinOp VBinLOr (node 52758) (node 52756)) &&
  ResultCheck.atw_b f (Result.P 52758 356 149) 1) &&
  (ResultCheck.atw_b f (Result.P 52756 509 440) 1 &&
  ResultCheck.drives_b f (Result.P 52738 296 92) 1 (VExprBinOp VBinLAnd (node 52735) (node 52737)))))) &&
  ((((ResultCheck.atw_b f (Result.P 52735 295 36) 1 &&
  ResultCheck.atw_b f (Result.P 52737 110 374) 1) &&
  (ResultCheck.drives_b f (Result.P 52735 295 36) 1 (VExprBinOp VBinLAnd (node 236267) (node 53168)) &&
  ResultCheck.atw_b f (Result.P 236267 849 295) 1)) &&
  ((ResultCheck.atw_b f (Result.P 53168 288 67) 1 &&
  ResultCheck.drives_b f (Result.P 52753 296 93) 1 (VExprBinOp VBinLAnd (node 52750) (node 52752))) &&
  (ResultCheck.atw_b f (Result.P 52750 295 37) 1 &&
  ResultCheck.atw_b f (Result.P 52752 110 375) 1))) &&
  (((ResultCheck.drives_b f (Result.P 52750 295 37) 1 (VExprBinOp VBinLAnd (node 236586) (node 53168)) &&
  ResultCheck.atw_b f (Result.P 236586 849 614) 1) &&
  (ResultCheck.drives_b f (Result.P 53292 352 181) 1 (VExprBinOp VBinLOr (node 53293) (VExprPriSelectConstRange (node 53194) (RV.num 1) (RV.num 1))) &&
  ResultCheck.drives_b f (Result.P 52757 355 258) 1 (VExprUniOp VUniNot (node 53292)))) &&
  ((ResultCheck.drives_b f (Result.P 52742 365 111) 1 (VExprUniOp VUniNot (node 56685)) &&
  ResultCheck.drives_b f (Result.P 52743 378 21) 1 (VExprBinOp VBinLAnd (node 52738) (node 52742))) &&
  (ResultCheck.atw_b f (Result.P 53293 296 933) 1 &&
  (ResultCheck.atw_b f (Result.P 56685 360 451) 1 &&
  ResultCheck.atw_b f (Result.P 52738 296 92) 1))))))=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma pinD52758 : row_at cells 356 149 = Some (assignment 52758 1 (VExprBinOp VBinLAnd (node 52753) (node 52757))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 52758 356 149) 1 (VExprBinOp VBinLAnd (node 52753) (node 52757)) (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW52753 : located 296 93 52753 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 52753 296 93) 1 (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW52757 : located 355 258 52757 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 52757 355 258) 1 (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW329610 : located 513 550 329610 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 329610 513 550) 1 (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW52744 : located 511 479 52744 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 52744 511 479) 1 (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinD329610 : row_at cells 513 550 = Some (assignment 329610 1 (ReadZero.keep 1 (node 52744))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 329610 513 550) 1 (ReadZero.keep 1 (node 52744)) (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinD52744 : row_at cells 511 479 = Some (assignment 52744 1 (VExprBinOp VBinLOr (node 52743) (node 52741))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 52744 511 479) 1 (VExprBinOp VBinLOr (node 52743) (node 52741)) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW52743 : located 378 21 52743 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 52743 378 21) 1 (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW52741 : located 509 439 52741 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 52741 509 439) 1 (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW329605 : located 513 551 329605 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 329605 513 551) 1 (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW52759 : located 511 480 52759 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 52759 511 480) 1 (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinD329605 : row_at cells 513 551 = Some (assignment 329605 1 (ReadZero.keep 1 (node 52759))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 329605 513 551) 1 (ReadZero.keep 1 (node 52759)) (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinD52759 : row_at cells 511 480 = Some (assignment 52759 1 (VExprBinOp VBinLOr (node 52758) (node 52756))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 52759 511 480) 1 (VExprBinOp VBinLOr (node 52758) (node 52756)) (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW52758 : located 356 149 52758 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 52758 356 149) 1 (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW52756 : located 509 440 52756 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 52756 509 440) 1 (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinD52738 : row_at cells 296 92 = Some (assignment 52738 1 (VExprBinOp VBinLAnd (node 52735) (node 52737))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 52738 296 92) 1 (VExprBinOp VBinLAnd (node 52735) (node 52737)) (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW52735 : located 295 36 52735 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 52735 295 36) 1 (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW52737 : located 110 374 52737 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 52737 110 374) 1 (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinD52735 : row_at cells 295 36 = Some (assignment 52735 1 (VExprBinOp VBinLAnd (node 236267) (node 53168))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 52735 295 36) 1 (VExprBinOp VBinLAnd (node 236267) (node 53168)) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW236267 : located 849 295 236267 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 236267 849 295) 1 (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW53168 : located 288 67 53168 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 53168 288 67) 1 (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinD52753 : row_at cells 296 93 = Some (assignment 52753 1 (VExprBinOp VBinLAnd (node 52750) (node 52752))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 52753 296 93) 1 (VExprBinOp VBinLAnd (node 52750) (node 52752)) (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW52750 : located 295 37 52750 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 52750 295 37) 1 (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW52752 : located 110 375 52752 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 52752 110 375) 1 (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinD52750 : row_at cells 295 37 = Some (assignment 52750 1 (VExprBinOp VBinLAnd (node 236586) (node 53168))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 52750 295 37) 1 (VExprBinOp VBinLAnd (node 236586) (node 53168)) (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinW236586 : located 849 614 236586 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 236586 849 614) 1 (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin53292 : row_at cells 352 181 = Some (assignment 53292 1 (VExprBinOp VBinLOr (node 53293) (VExprPriSelectConstRange (node 53194) (RV.num 1) (RV.num 1)))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 53292 352 181) 1 (VExprBinOp VBinLOr (node 53293) (VExprPriSelectConstRange (node 53194) (RV.num 1) (RV.num 1))) (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin52757 : row_at cells 355 258 = Some (assignment 52757 1 (VExprUniOp VUniNot (node 53292))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 52757 355 258) 1 (VExprUniOp VUniNot (node 53292)) (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin52742 : row_at cells 365 111 = Some (assignment 52742 1 (VExprUniOp VUniNot (node 56685))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 52742 365 111) 1 (VExprUniOp VUniNot (node 56685)) (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pin52743 : row_at cells 378 21 = Some (assignment 52743 1 (VExprBinOp VBinLAnd (node 52738) (node 52742))).
Proof. exact (ResultCheck.drives_ok page_mask (Result.P 52743 378 21) 1 (VExprBinOp VBinLAnd (node 52738) (node 52742)) (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinL53293 : located 296 933 53293 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 53293 296 933) 1 (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))). Qed.
Local Lemma pinL56685 : located 360 451 56685 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 56685 360 451) 1 (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))))). Qed.
Local Lemma pinL52738 : located 296 92 52738 1.
Proof. exact (ResultCheck.atw_ok page_mask (Result.P 52738 296 92) 1 (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ pin_certificate))))))))))))). Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.

Import StqFastTypeQBHeldFeedback.
Lemma held : flag st 52758=true -> flag st 52753=true /\ flag st 56672=true.
Proof.
 intro T. destruct (high _ _ H (ReadZero.L 52758 356 149) (ReadZero.L 52753 296 93) (ReadZero.L 52757 355 258) pinD52758 pinW52753 pinW52757 T) as [A B].
 change (flag st 52753=true) in A. change (flag st 52757=true) in B.
 split;[exact A|]. destruct (flag st 56672) eqn:F;[reflexivity|].
 pose proof (proj1 (ExAluArb.grant0 _ _ H A F)) as W53194.
 pose proof (tap_bit _ _ H _ _ _ pinL53293) as W53293. unfold PhysicalGuard.read in W53293. fold (rd d st) in W53293.
 assert (W53292:rd d st 53292=value 1 1).
 { apply (Frame.compute _ _ H _ _ _ _ _ 1 pin53292).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W53293,W53194. destruct (flag st 53293);reflexivity. }
 assert (W52757:rd d st 52757=value 1 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ 0 pin52757).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W53292. reflexivity. }
 pose proof (ReadRoute.bit_value _ _ _ false W52757). congruence.
Qed.
Lemma issued : rd d st 2=value 1 1 -> flag st 56685=true ->
 flag st 329610=true -> flag st 329605=true -> flag st 52753=true /\ flag st 56672=true.
Proof.
 intros R Q M A.
 pose proof (tap_bit _ _ H _ _ _ pinL56685) as W56685. unfold PhysicalGuard.read in W56685. fold (rd d st) in W56685.
 pose proof (tap_bit _ _ H _ _ _ pinL52738) as W52738. unfold PhysicalGuard.read in W52738. fold (rd d st) in W52738.
 rewrite Q in W56685.
 assert (W52742:rd d st 52742=value 1 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ 0 pin52742).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W56685. reflexivity. }
 assert (W52743:rd d st 52743=value 1 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ 0 pin52743).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr]. fold (rd d st). rewrite W52738,W52742. destruct (flag st 52738);reflexivity. }
 change (flag st (id (ReadZero.L 329610 513 550))=true) in M.
 rewrite (validity d st H (ReadZero.L 329610 513 550) (ReadZero.L 52744 511 479) pinW329610 pinW52744 pinD329610 R) in M.
 destruct (split_or d st H (ReadZero.L 52744 511 479) (ReadZero.L 52743 378 21) (ReadZero.L 52741 509 439) pinD52744 pinW52743 pinW52741 M) as [PM|IM].
 { change (flag st 52743=true) in PM. pose proof (ReadRoute.bit_value _ _ _ false W52743). congruence. }
 change (flag st (id (ReadZero.L 329605 513 551))=true) in A.
 rewrite (validity d st H (ReadZero.L 329605 513 551) (ReadZero.L 52759 511 480) pinW329605 pinW52759 pinD329605 R) in A.
 destruct (split_or d st H (ReadZero.L 52759 511 480) (ReadZero.L 52758 356 149) (ReadZero.L 52756 509 440) pinD52759 pinW52758 pinW52756 A) as [PA|IA].
 - exact (held PA).
 - pose proof (distinct d st H ExAluDispatch0.port (ReadZero.L 52740 402 350) (ReadZero.L 52741 509 439) ExAluDispatch0.connection
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) IM) as D. change (flag st 52756=false) in D. change (flag st 52756=true) in IA. congruence.
Qed.
End Circuit.
Lemma carry st after : PrfEdge.timing st after -> flag st 56685=true ->
 flag after 52738=true -> flag after 52753=true -> (exists a,observed a after) ->
 flag st 52753=true /\ flag st 56672=true.
Proof.
 intros T Q M A [a O].
 pose proof (StqFastTypeQBHeldFeedback.enabled a after O (ReadZero.L 52738 296 92) (ReadZero.L 52735 295 36) (ReadZero.L 52737 110 374) (ReadZero.L 53168 288 67) (ReadZero.L 236267 849 295) pinD52738 pinW52735 pinW52737 pinD52735 pinW236267 pinW53168 M) as EM.
 rewrite (StqFastTypeQBHeldFeedback.captured _ _ (ReadZero.L 236267 849 295) (ReadZero.L 329610 513 550) T ltac:(vm_compute;repeat constructor;discriminate)) in EM.
 pose proof (StqFastTypeQBHeldFeedback.enabled a after O (ReadZero.L 52753 296 93) (ReadZero.L 52750 295 37) (ReadZero.L 52752 110 375) (ReadZero.L 53168 288 67) (ReadZero.L 236586 849 614) pinD52753 pinW52750 pinW52752 pinD52750 pinW236586 pinW53168 A) as EA.
 rewrite (StqFastTypeQBHeldFeedback.captured _ _ (ReadZero.L 236586 849 614) (ReadZero.L 329605 513 551) T ltac:(vm_compute;repeat constructor;discriminate)) in EA.
 destruct T as (d&j&H&_&R&_). exact (issued _ _ H R Q EM EA).
Qed.
End StqFastTypeQBHeldCarry0.
