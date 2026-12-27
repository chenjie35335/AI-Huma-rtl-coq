From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutDecl HumaDutGuard.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutCapture HumaDutCapture0 HumaDutSlots HumaDutSlotsBank0 HumaDutPriority
 HumaDutEdge HumaDutEdgeRetire HumaDutMatchReplay HumaDutGprOrigin HumaDutGprOriginCommit
 HumaDutGprCommit HumaDutGprData HumaDutGprAddr HumaDutGprPositive HumaDutCsrEvent HumaDutCsrIrq
 HumaDutLdEnable HumaDutStqFastTypeQNoA HumaDutFrontTranslation HumaDutFrontRetired HumaDutSharedIssue
 HumaDutPipelineWidth HumaDutPipelineBranch HumaDutNpcDeepVector HumaDutNpcDeepRaw HumaDutSqNextReplay
 HumaDutRobDonePhysical HumaDutExLoadReplay HumaDutChecker HumaDutCsrPathExact.
From coqutil.Z Require Import BitOps.
Import Frame Bus Capture.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutPipelineJump HumaDutPipelineControl HumaDutUpperExecution
 HumaDutArbReplay.
From Huma Require Import HumaDutGprLastOp HumaDutWbRobNonzero HumaDutWbRobOrdinary HumaDutPrf
 HumaDutStqFastTypeLink HumaDutStateNextSource HumaDutStateNextInput HumaDutStqWrite
 HumaDutWbRobExecution HumaDutWbRobRetained HumaDutRobDonePort HumaDutWbRobOwned
 HumaDutCsrPathIqMoveType HumaDutArithmeticMask.
From Huma Require Import HumaDutPipelineDestination HumaDutPipelineWriteback HumaDutCsrPathGpr.
From Huma Require Import HumaDutPipelineLink HumaDutPipelineLinkSource HumaDutPipelineLinkGrant
 HumaDutPipelineResult HumaDutPipelineImmediateStall HumaDutPipelineImmediateEval
 HumaDutPipelineImmediateTrace HumaDutPipelineImmediateOp HumaDutPipelineLinkTrace.
Module PipelineLinkReturn.
Section Jump.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env (S j)).
Let x:=MatchReplay.dispatched s j i.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Theorem producer : StqFastTypeQNoA.rv32im s j -> LdEnable.trap old=false ->
 CsrIrq.arbitration old st -> PipelineJump.legal x -> bitSlice x 7 12<>0 ->
 PipelineLink.producer s j i.
Proof.
 intros N T A J NZ.
 pose proof (DutEdge.previous _ _ _ _ L) as D.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I0.
 pose proof (GprOriginCommit.dispatched _ _ _ _ i L I0 E
   (SharedIssue.consistent _ _ _ _ i D (or_intror (FrontRetired.history _ _ _ _ D N)))) as Origin.
 fold x in Origin.
 pose proof (PipelineDestination.nonzero _ _ _ _ L E N T A J NZ
    (or_intror (StqFastTypeQNoA.plain _ _ _ _ D N))) as Tag.
 assert (Data:UpperExecution.data s j i true (Capture.prior old i pc pc_in) 4).
 { refine (PipelineResult.run init env s j i
     (fun v z=>UpperExecution.execution v true (Capture.prior old i pc pc_in) 4 z)
     L E N Tag (PipelineDestination.ordinary _ _ _ _ L E N T J) _).
   intros t m Alloc p P Clear.
   assert (Jump:PipelineLinkTrace.jumps x) by (destruct J as [Y|[Y _]];[right|left];exact Y).
   pose proof (PipelineLinkSource.allocated _ _ _ _ _ _ _ L E Alloc T
     (eq_rect _ PipelineLinkTrace.jumps Jump _ Origin)
     ltac:(rewrite <-Origin;exact NZ)) as Ctrl.
   rewrite <-Origin in Ctrl.
   refine (PipelineImmediateStall.forward init env s j i t m p (Capture.prior old i pc pc_in)
     PipelineImmediateEval.Plus 4 x true L E N _ _ I (fun H=>False_rect _ (H eq_refl))
     (PipelineDestination.ordinary _ _ _ _ L E N T J t m Alloc) Ctrl Alloc P _).
   - unfold PipelineImmediateTrace.imm_bit. destruct Jump as [->| ->];reflexivity.
   - unfold PipelineImmediateOp.matches,PipelineImmediateTrace.fn. destruct Jump as [->| ->];reflexivity.
   - intros u U En Y q Q G _. pose proof (proj1 Q) as R.
     destruct (PipelineLinkGrant.issued init env s j t m q u L E N T J Alloc ltac:(lia) U G) as [B V].
     exact (conj V B). }
 destruct Data as (Z&Delivery&Value).
 exact (conj Z (conj (fun t m B=>proj2 (Delivery t m B)) Value)).
Qed.
End Jump.
End PipelineLinkReturn.
