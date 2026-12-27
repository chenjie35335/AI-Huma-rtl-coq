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
Module PipelineLink.
Import WbRobNonzero.
Definition producer (s:nat->IFF) j i :=
 ArithmeticMask.data s j i (fun st a=>UpperExecution.selected st a true (Capture.prior (fst(s j)) i pc pc_in) 4).
Definition supply (env:nat->State) s j i :=
 producer s j i \/
 PipelineWriteback.data s j i (fun st a=>UpperExecution.selected st a true (Capture.prior (fst(s j)) i pc pc_in) 4).
Section Jump.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env (S j)).
Let x:=MatchReplay.dispatched s j i.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis T:LdEnable.trap old=false.
Hypothesis A:CsrIrq.arbitration old st.
Hypothesis J:PipelineJump.legal x.
Lemma mask t m :
 allocated_lane s j (RobPhysical.index old i) t m -> WbRobExecution.expects s t m.
Proof.
 intro B. exact (WbRobOrdinary.mask _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) B
   (PipelineDestination.ordinary _ _ _ _ L E N T J _ _ B)).
Qed.
Lemma supplied : bitSlice x 7 12<>0 -> supply env s j i -> producer s j i.
Proof.
 intros NZ [P|P];[exact P|].
 pose proof (DutEdge.previous _ _ _ _ L) as D.
 exact (PipelineWriteback.reduce _ _ _ _ _ _ L E N
   (PipelineDestination.ordinary _ _ _ _ L E N T J)
   (PipelineDestination.nonzero _ _ _ _ L E N T A J NZ (or_intror (StqFastTypeQNoA.plain _ _ _ _ D N))) P).
Qed.
Lemma execute : producer s j i ->
 UpperExecution.data s j i true (Capture.prior old i pc pc_in) 4.
Proof.
 intros (NZ&G&Sel). refine (conj NZ (conj _ Sel)). intros t m Alloc.
 exact (conj (mask _ _ Alloc) (G t m Alloc)).
Qed.
Lemma result : (bitSlice x 7 12<>0 -> producer s j i) -> PipelineJump.value s j i x.
Proof.
 intros P NZ. rewrite <- (ExLoadReplay.on_trace _ _ _ _ i (DutEdge.previous _ _ _ _ L)).
 exact (UpperExecution.result_at _ _ _ _ _ _ _ _ L E (proj1 (proj1 (orb_false_iff _ _) T)) (execute (P NZ))).
Qed.
Theorem registers n : (62<=n<=70)%nat ->
 ((69<=n)%nat -> bitSlice x 7 12<>0 -> producer s j i) -> PhysicalEvent.passes st n.
Proof.
 intros W P. destruct (le_dec n 66) as [B|B].
 - exact (PipelineWidth.sources _ _ _ _ L N n ltac:(lia)).
 - destruct (le_dec n 68) as [C|C].
   + refine (GprAddr.on_trace _ _ _ _ L n ltac:(lia) _). intro.
     destruct (PipelineJump.address _ _ _ _ L E N T A J) as [X Z].
     apply GprPositive.needs. exact (eq_trans X (eq_sym Z)).
   + refine (GprData.writeback _ _ _ _ L _ n ltac:(lia)).
     apply (proj1 (GprCommit.equivalent _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E))).
     exact (PipelineJump.commit _ _ _ _ L E N T A J (result (P ltac:(lia)))).
Qed.
Theorem zero : bitSlice x 7 12=0 ->
 forall n,(62<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof. intros Z n W. exact (registers n W (fun _ K=>False_rect _ (K Z))). Qed.
Theorem checker : PipelineControl.route env s j i ->
 (bitSlice x 7 12<>0 -> producer s j i) ->
 FrontTranslation.memory env s j -> CsrPathExact.required env s j i -> PhysicalChecker.checked st.
Proof.
 intros R P. exact (PipelineControl.checker _ _ _ _ L E R (fun _=>or_introl (result P))).
Qed.
End Jump.
End PipelineLink.
