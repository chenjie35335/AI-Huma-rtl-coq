From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaDutGprPositiveMask.

From Huma Require Import HumaDutStqFastTypeAmoIssue HumaDutStqFastTypeAmoTree.
From Huma Require Import HumaDutStqFastTypeQBDMask HumaDutStqFastTypeQBDFf
 HumaDutStqFastTypeAmoWire HumaDutStqFastTypeAmoEdge HumaDutLoadCore HumaDutReadRoute
 HumaDutCsrIrq HumaDutArbKill.
Import LoadLogic ReadZero.
From Huma Require Import HumaDutBus HumaDutGuard HumaDutTrace HumaDutEdge HumaDutMatchDecodeBus HumaDutTrapLogic HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutWbBase HumaDutPipelineLoadBusyPins HumaDutStqFastTypeAmoCond.
Import Bus PipelineLoadBusyPins.
From Huma Require Import HumaDutWbRobMask HumaDutPipelineLoadBusyEdge HumaDutPipelineLoadBusySelect HumaDutPipelineLoadBusyReady.
From Huma Require Import HumaDutNpcDeepLdIqLayout HumaDutNpcDeepLdIqStage HumaDutNpcDeepLdIqOneHot.
Module PipelineLoadBusyIssue.
Import PipelineLoadBusyEdge PipelineLoadBusyReady.
Definition test f i:=StqFastTypeQBDMask.drives_b f (c0 (at_row i)) 1 (VExprUniOp VUniNot (op (blocked (line i)))).
Lemma checked : let f:=WbRobMask.cache [103]%nat in forallb (test f) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma issued d st l i : observed d st -> (l<4)%nat -> (i<64)%nat ->
 Bus.pick st 1 (NpcDeepLdIqLayout.take l i)=1 -> waiting st i=false.
Proof.
 intros H L0 I R0.
 pose proof (open2 _ _ _ H I (PipelineLoadBusySelect.active _ _ _ _ H L0 I R0)) as Y.
 pose proof (proj1 (forallb_forall _ _) checked _ (proj2 (in_seq 64 0 i) ltac:(lia))) as D. unfold test in D.
 rewrite (ReadRoute.bit_value _ _ _ _ (ArbKill.invert _ _ H _ _ _ _ _
    (StqFastTypeQBDMask.drives_ok _ _ _ _ D) (state _ _ _ H I))),negb_true_iff,orb_false_iff in Y.
 exact (proj1 Y).
Qed.
End PipelineLoadBusyIssue.
