From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import Bus LoadLogic ReadZero Select.
From Huma Require Import HumaDutCapture.

From Huma Require Import HumaDutMatchExtract HumaDutMatchFtqLogic HumaDutWbRobOrdinary.
From Huma Require Import HumaDutGprOriginMatch.

From Huma Require Import HumaDutNpcDeepFlow HumaDutGprOriginMatch.
From Huma Require Import HumaDutNpcDeepSrcPins HumaDutNpcDeepSrcFlow HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPipelineOperandBranchBits HumaDutCsrPathIqOperandMask
 HumaDutNpcDeepSrcCircuit HumaDutStqFastTypeQBDTag HumaDutWbRobOrdinary.
From Huma Require Import HumaDutCsrPathIqEnRoute HumaDutPipelineBruBusyEnSent HumaDutNpcDeepLdIqWakeRules HumaDutStqFastTypeQBWakeDemand.
Module PipelineBruBusyRaw.
Import MatchExtract.
Lemma enabled init env s t m (b:bool):
 DutTrace.legal init env s (S t) -> (m<8)%nat ->
 let z:=WbRobOrdinary.packet s t m in let x:=GprOriginMatch.insn z in
 cut z 8 1=0 -> (x mod 128=99 \/ (x mod 128=103 /\ b=false)) ->
 flag (fst(s(S t))) (id (StqFastTypeQBWakeDemand.src2 (NpcDeepLdIqWakeRules.entry b m)))=true.
Proof.
 intros L I z x F Op. destruct (DutEdge.at_edge _ _ _ _ L) as [u [G U]].
 unfold flag. apply Z.eqb_eq.
 destruct b.
 - destruct Op as [O|[_ Bad]];[|discriminate].
   destruct (PipelineOperandBranchBits.sent _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I O F) as [_ Y].
   assert (W:id (StqFastTypeQBWakeDemand.src2 (NpcDeepLdIqWakeRules.entry true m))=id (CsrPathIqEnRoute.lo m))
     by (do 8 (destruct m;[reflexivity|]);lia).
   rewrite W. exact (eq_trans (Capture.capture _ _ _ G U _ _ _ (CsrPathIqOperandMask.low _ I)) Y).
 - destruct (NpcDeepSrcFlow.layout NpcDeepSrcFlow.Src m I) as (_&_&_&_&_&_&FF).
   assert (W:id (StqFastTypeQBWakeDemand.src2 (NpcDeepLdIqWakeRules.entry false m))=NpcDeepSrcFlow.ren NpcDeepSrcFlow.Src m)
     by (do 8 (destruct m;[reflexivity|]);lia).
   rewrite W. refine (eq_trans (Capture.capture _ _ _ G U _ _ _ FF) _).
   destruct Op as [O|[O _]].
   + exact (proj1 (PipelineOperandBranchBits.sent _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I O F)).
   + exact (PipelineBruBusyEnSent.sent _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I O F).
Qed.
End PipelineBruBusyRaw.
