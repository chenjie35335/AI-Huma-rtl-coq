From Coq Require Import ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutSlots HumaDutFrame HumaDutPriority HumaDutEdge
 HumaDutEdgeRetire HumaDutPipelineBranch HumaDutPipelineBranchRoute HumaDutPipelineFlow
 HumaDutPipelineWidth HumaDutPipelineStore HumaDutPipelineArithmetic HumaDutPipelineIntegerReport
 HumaDutStqFastTypeQNoA HumaDutOrdinaryEntry HumaDutStqProtocol HumaDutLoadHistory HumaDutGprOrigin
 HumaDutGprOriginMatch HumaDutGprOriginCommit HumaDutSharedIssue HumaDutFrontRetired
 HumaDutFrontTranslation HumaDutCsrPathExact HumaDutStoreDecoded HumaDutStoreRetirement
 HumaDutStoreBank HumaDutArithmetic HumaDutNormalBank HumaDutSequential HumaDutRdStep
 HumaDutLdEnable HumaDutCsrEvent HumaDutChecker.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutPipelineLink HumaDutPipelineLinkReturn HumaDutPipelineJump
 HumaDutPipelineNoWrite HumaDutGprPositiveLookup.
From Huma Require Import HumaDutWalkNextMode HumaDutRefinement.
From Huma Require Import HumaDutPipelineBruBusyRoute HumaDutPipelineStoreWindow
 HumaDutPipelineDirect HumaDutPipelineWalk HumaDutKnownMismatch HumaDutBus HumaDutMatchReplay.
From coqutil.Z Require Import BitOps.
Module PipelineBruBusyChecker.
Definition sources (s:nat->IFF) j x :=
 x mod 128=111 \/
 (x mod 128=99 /\ bitSlice x 15 20=bitSlice x 20 25) \/
 (bitSlice x 15 20=0 /\ (x mod 128=99 -> bitSlice x 20 25=0)) \/
 PipelineStoreWindow.quiet s j.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis C:OrdinaryEntry.clear old st.
Hypothesis BrOp:PipelineBranch.supported x.
Hypothesis D:sources s j x.
Lemma route : PipelineFlow.route env s j i.
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (GprOriginCommit.dispatched _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E
     (SharedIssue.consistent _ _ _ _ i P (or_intror (FrontRetired.history _ _ _ _ P N)))) as X.
 fold x in X. rewrite <-X in BrOp,D.
 destruct D as [J|[[Br Eq]|[[Z W]|Q]]].
 - exact (PipelineFlow.jal _ _ _ N C J).
 - exact (PipelineBranchRoute.same_register _ _ _ _ L E N C BrOp Br Eq).
 - exact (PipelineBranchRoute.route _ _ _ _ L E N C BrOp (PipelineBranchRoute.zero _ _ _ Z W)).
 - exact (PipelineBruBusyRoute.route _ _ _ _ L E N0 C BrOp Q).
Qed.
Lemma facts : NormalBank.common old st i (Sequential.fetch env s j i) /\
 (forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n).
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (FrontRetired.history _ _ _ _ P N) as H.
 pose proof (FrontRetired.active _ _ _ _ L E H) as R.
 pose proof route as R0.
 destruct R0 as (_&_&K&_). split.
   + destruct (PipelineFlow.entry _ _ _ _ L E C) as [T A].
     destruct (Frame.at_edge _ _ _ _ L) as [d J].
     pose proof T as U. unfold LdEnable.trap in U. apply orb_false_iff in U as [U V].
     pose proof (RdStep.accepted d st old J (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) A U V) as Acc.
     refine (conj T (conj (proj1 C) (conj _ (conj _ (conj A (conj Acc
       (proj1 (PipelineWidth.instruction _ _ _ _ L N E))))))));
       rewrite <- (proj1 (FrontRetired.exact_word _ _ _ _ i P R));fold i;
       destruct (proj1 K) as [J0|[J0|J0]];rewrite J0;discriminate.
   + exact (fun n => PipelineFlow.priority _ _ _ _ L E n route).
Qed.
Theorem passes n : (n<2 \/ 12<=n<=70)%nat ->
 (n=37%nat \/ n=51%nat -> CsrPathExact.required env s j i) -> PhysicalEvent.passes st n.
Proof.
 intros [Y|Y] Q.
 - exact (NormalBank.parcels _ _ _ _ L (proj1 facts) n Y).
 - exact (NormalBank.priority_range _ _ _ _ L E (proj1 facts) (proj2 facts) n Y
      (fun Mask=>proj2 (CsrPathExact.bridge _ _ _ _ L E) (Q Mask))).
Qed.
Theorem passes_iff n : (n<2 \/ 12<=n<=70)%nat ->
 (PhysicalEvent.passes st n <-> (n=37%nat \/ n=51%nat -> CsrPathExact.required env s j i)).
Proof.
 intro B. split;[|exact (passes n B)].
 intros Pass [->| ->];destruct (CsrPathExact.masks _ _ _ _ L E (proj1 facts)) as [M Q].
 - exact (proj1 M Pass).
 - exact (proj1 Q Pass).
Qed.
Theorem port n : (n<=70)%nat ->
 ((2<=n<=11)%nat -> FrontTranslation.memory env s j) ->
 (n=37%nat \/ n=51%nat -> CsrPathExact.required env s j i) ->
 PhysicalEvent.passes st n.
Proof.
 intros B M Csr.
 destruct (lt_dec n 2);[apply passes;[lia|exact Csr]|].
 destruct (lt_dec n 12);[|apply passes;[lia|exact Csr]].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ P N)) as R.
 pose proof (proj2 (FrontTranslation.reduce _ _ _ _ L
   (or_intror (conj (or_intror R) (M ltac:(lia)))))) as Tr.
 exact (WalkMode.on_event _ _ _ _ L E (proj2 (PipelineFlow.entry _ _ _ _ L E C))
   (fun _=>Refinement.translation_records _ _ _ _ L E Tr) n ltac:(lia)).
Qed.
Theorem checker : FrontTranslation.memory env s j ->
 (PhysicalChecker.checked st <-> CsrPathExact.required env s j i).
Proof.
 intro M. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ P N)) as R.
 exact (CsrPathExact.all_ports _ _ _ _ L E (proj1 facts) (proj2 facts)
   (proj2 (FrontTranslation.reduce _ _ _ _ L (or_intror (conj (or_intror R) M))))).
Qed.
Lemma no_data : ~PipelineWalk.access x.
Proof.
 intros [A|A];destruct (proj1 BrOp) as [K|[K|K]];congruence.
Qed.
Lemma translated : PipelineWalk.fetch env s j i -> FrontTranslation.memory env s j.
Proof.
 intro W. exact (PipelineWalk.memory _ _ _ _ L E N (conj W (fun A=>False_rect _ (no_data A)))).
Qed.
Theorem walk : PipelineWalk.fetch env s j i ->
 (PhysicalChecker.checked st <-> ~KnownMismatch.seip env s j i).
Proof. intro W. rewrite <-KnownMismatch.seip_iff. exact (checker (translated W)). Qed.
Theorem direct : PipelineDirect.direct old ->
 (PhysicalChecker.checked st <-> ~KnownMismatch.seip env s j i).
Proof.
 intros [Z|M];rewrite <-KnownMismatch.seip_iff;apply checker.
 - exact (PipelineWalk.bypass _ _ _ _ L E N Z).
 - exact (PipelineWalk.machine _ _ _ _ L E N M (fun A=>False_rect _ (no_data A))).
Qed.
Theorem exact_port n : (n<=70)%nat ->
 ((2<=n<=11)%nat -> PipelineWalk.fetch env s j i) ->
 (PhysicalEvent.passes st n <-> (n=37%nat \/ n=51%nat -> ~KnownMismatch.seip env s j i)).
Proof.
 intros Bound M. rewrite <- KnownMismatch.seip_iff. split.
 - intros P V. exact (proj1 (passes_iff n ltac:(lia)) P V).
 - exact (port n Bound (fun X=>translated (M X))).
Qed.
End Step.
End PipelineBruBusyChecker.
