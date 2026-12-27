From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrEvent
  HumaDutCsrSlots0 HumaDutCsrExact HumaDutCsrAlias HumaDutCsrReadonly
  HumaDutCsrWrite HumaDutCsrIrq HumaDutCsrStep HumaDutEdge.
Import CsrRoute PhysicalEvent.
From Huma Require Import HumaDutCsr HumaDutCsrCommands HumaDutLoadCore HumaDutLoadDecode
  HumaDutCsrSlots1 HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4.
Import LoadLogic CsrCommands.
From Huma Require Import HumaDutBankRef HumaDutBankPins HumaDutEdgeRetire.
Import BankRef BankPins CsrWrite.
From Huma Require Import HumaDutBankDut HumaDutCsrPrecise HumaCsrBank HumaCsr.
Import PhysicalCsr.
Local Open Scope Z_scope.
From Huma Require Import HumaDutBankStep HumaDutCsrRead HumaDutCsrPins HumaDutLoadHistory
  HumaDutLoadFetch HumaDutRobFlags HumaDutReadRoute.
From Huma Require HumaEmbed.
From Huma Require Import HumaDutBankRead HumaDutTrapLogic HumaDutTrapAgreement HumaDutTrapPriority
  HumaDutTrapCases HumaDutLdEnable HumaDutInterrupt HumaDutRetire.
From Huma Require Import HumaDutPc HumaDutInput HumaDutSeqDecode.
From Huma Require Import HumaDutModeDut.
Import ModeDut.
From Huma Require Import HumaDutModeTrace.
From Huma Require Import HumaDutStatusBits HumaDutStatusData HumaDutStatusGate.
From Huma Require Import HumaDutArbMerge HumaDutWbBase.
From Huma Require Import HumaDutTrapNext HumaDutCsrNormalInject.
From Huma Require Import HumaCsrChecker HumaDutIrqEnabled.
From Huma Require Import HumaDutTrapNextWrite.
From Huma Require Import HumaDutIrqPack HumaDutIrqDeleg HumaDutIrqCapture HumaDutIrqCandidates.
From Huma Require Import HumaDutTrapNextReplay.
From Huma Require Import HumaDutTrapNextIrq HumaDutCsrNormalPort HumaDutSeip.
From Huma Require Import HumaDutCsrPathWrite HumaDutIrqBits HumaDutReadZero.
From Huma Require Import HumaDutCsrPathInject.
From Huma Require Import HumaDutCsrPathStep HumaDutGrant HumaDutCsrNormalBuffer HumaDutCsrNormalHistory
 HumaDutCsrNormalReadDut HumaDutCsrNormalData LatestVisibleWrite.

From Huma Require Import HumaDutCsrNormalAlias HumaDutCsrNormalMasks HumaDutCsrNormalAligned HumaDutCsrNormalBitMatch HumaDutCsrNormalTrim HumaDutCsrNormalImmediate HumaDutCsrNormalOrigin HumaDutCsrPathCommand.
Import StatusBits IrqPack CsrNormalData CsrNormalAlias.
Local Open Scope Z_scope.
From Huma Require Import HumaDutStatusOther HumaDutCsrNormalStatus.
From Huma Require Import HumaDutPipelineStatusPack.
From Huma Require Import HumaDutLoadAddress.
Module PipelineStatusWarl.
Definition mpp z := if (z =? 3) || (z =? 1) || (z =? 0) then z else 3.
Definition sd x := Z.b2z (field x 13 2 =? 3).
Definition fixup x := parts (parts (sd x) (field x 13 18) 1 18)
 (parts (mpp (field x 11 2)) (field x 0 11) 2 11) 19 13.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma compare k p n e x c :
 row_at cells p n=Some (assignment k 1 (VExprBinOp VBinEq e (RV.lit 2 c))) ->
 G 2 e x -> 0<=c<4 -> B k (x =? c).
Proof.
 intros R [X Y] C. apply (compute _ _ H _ _ _ _ _ _ R).
 unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in Y. rewrite Y.
 assert (D:x=0 \/ x=1 \/ x=2 \/ x=3) by lia.
 assert (F:c=0 \/ c=1 \/ c=2 \/ c=3) by lia.
 destruct D as [->|[->|[->| ->]]];destruct F as [->|[->|[->| ->]]];reflexivity.
Qed.
Lemma zero k p n e x :
 row_at cells p n=Some (assignment k 1 (VExprUniOp VUniNot e)) ->
 G 2 e x -> B k (x =? 0).
Proof.
 intros R [X Y]. apply (compute _ _ H _ _ _ _ _ _ R).
 unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in Y. rewrite Y.
 assert (D:x=0 \/ x=1 \/ x=2 \/ x=3) by lia.
 destruct D as [->|[->|[->| ->]]];reflexivity.
Qed.
Lemma assembled k p n a b c u v w
 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 p7 n7 :
 located p n k 32 ->
 row_at cells p1 n1=Some (assignment u 1 (VExprBinOp VBinEq (slice k 11 2) (RV.lit 2 3))) ->
 row_at cells p2 n2=Some (assignment v 1 (VExprBinOp VBinEq (slice k 11 2) (RV.lit 2 1))) ->
 row_at cells p3 n3=Some (assignment w 1 (VExprBinOp VBinBOr (node u) (node v))) ->
 forall r,
 row_at cells p4 n4=Some (assignment r 1 (VExprUniOp VUniNot (slice k 11 2))) ->
 row_at cells p5 n5=Some (assignment b 1 (VExprBinOp VBinBOr (node w) (node r))) ->
 row_at cells p6 n6=Some (assignment c 2 (VExprCond (node b) (slice k 11 2) (RV.lit 2 3))) ->
 row_at cells p7 n7=Some (assignment a 1 (VExprBinOp VBinEq (slice k 13 2) (RV.lit 2 3))) ->
 G 32 (StatusOther.assemble a k c) (fixup (word st k)).
Proof.
 intros L T U V r W Y Z F.
 pose proof (slice_good d st H k 11 2 p n L ltac:(lia) ltac:(lia) ltac:(lia)) as P.
 pose proof (slice_good d st H k 13 2 p n L ltac:(lia) ltac:(lia) ltac:(lia)) as Q.
 pose proof (gate_or _ _ H _ _ _ _ _ _ _ Y
   (gate_or _ _ H _ _ _ _ _ _ _ V (compare _ _ _ _ _ _ T P ltac:(lia)) (compare _ _ _ _ _ _ U P ltac:(lia)))
   (zero _ _ _ _ _ W P)) as M.
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ 3 Z ltac:(lia) M P ltac:(split;[lia|reflexivity])) as PP.
 pose proof (compare _ _ _ _ _ _ F Q ltac:(lia)) as SD.
 assert (S:G 1 (node a) (sd (word st k))).
 { split. - unfold sd. destruct (field (word st k) 13 2 =? 3); unfold Z.b2z;lia. - exact SD. }
 exact (LoadAddress.combine d st 19 13 _ _ _ _ ltac:(lia) ltac:(lia)
  (LoadAddress.combine d st 1 18 _ _ _ _ ltac:(lia) ltac:(lia) S
    (slice_good d st H k 13 18 p n L ltac:(lia) ltac:(lia) ltac:(lia)))
  (LoadAddress.combine d st 2 11 _ _ _ _ ltac:(lia) ltac:(lia) PP
    (slice_good d st H k 0 11 p n L ltac:(lia) ltac:(lia) ltac:(lia)))).
Qed.
End Circuit.
End PipelineStatusWarl.
