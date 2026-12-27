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
Module PipelineNormal.
Definition request env s j i x :=
 PipelineIntegerReport.request s j i x \/
 (PipelineBranch.supported x /\ (PipelineBranchRoute.wake s j i x \/ PipelineBranchRoute.identical s j i x)) \/
 (StqProtocol.stores (LoadHistory.key x)=true /\ PipelineStore.inputs env s j i x).
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis C:OrdinaryEntry.clear old st.
Hypothesis D:request env s j i x.
Lemma facts : NormalBank.common old st i (Sequential.fetch env s j i) /\
 (forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n).
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (FrontRetired.history _ _ _ _ P N) as H.
 pose proof (FrontRetired.active _ _ _ _ L E H) as R.
 destruct D as [Int|[[B W]|[S0 Data]]].
 - split.
   + exact (Arithmetic.common _ _ _ _ L E (PipelineArithmetic.normal_clear _ _ _ _ L N E
       (conj C (PipelineIntegerReport.encoding _ _ _ _ Int)))).
   + exact (PipelineIntegerReport.priority_clear _ _ _ _ L N E Int C).
 - pose proof (GprOriginCommit.dispatched _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E
     (SharedIssue.consistent _ _ _ _ i P (or_intror H))) as X.
   fold x in X. rewrite <-X in B,W. split.
   + destruct (PipelineFlow.entry _ _ _ _ L E C) as [T A].
     destruct (Frame.at_edge _ _ _ _ L) as [d J].
     pose proof T as U. unfold LdEnable.trap in U. apply orb_false_iff in U as [U V].
     pose proof (RdStep.accepted d st old J (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) A U V) as Acc.
     refine (conj T (conj (proj1 C) (conj _ (conj _ (conj A (conj Acc
       (proj1 (PipelineWidth.instruction _ _ _ _ L N E))))))));
       rewrite <- (proj1 (FrontRetired.exact_word _ _ _ _ i P R));fold i;
       destruct (proj1 B) as [K|[K|K]];rewrite K;discriminate.
   + intros n Y. refine (PipelineFlow.priority _ _ _ _ L E n _ Y).
     destruct W as [W|W].
     * exact (PipelineBranchRoute.history _ _ _ _ L E N C B W).
     * exact (PipelineBranchRoute.alias _ _ _ _ L E N C B W).
 - destruct C as (F&A&Z). destruct (OrdinaryEntry.quiet _ _ _ _ L E F A) as [T Y].
   pose proof (FrontTranslation.known _ _ _ _ L (FrontRetired.initialized _ _ _ _ i P R)) as Sent.
   pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as X. fold i x in X.
   rewrite X in S0,Data.
   assert (Packet:StoreDecoded.packet env s j i).
   { apply (StoreDecoded.issued_packet _ _ _ _ L E T Y Z).
     exact (conj S0 (conj (or_introl (proj1 (FrontRetired.reduce _ _ _ _ _ P R)))
       (or_intror (conj N Data)))). }
   pose proof (proj1 (StoreDecoded.decode _ _ _ _ L E)
     (conj T (conj Y (conj Z (conj F (conj Sent Packet)))))) as Normal.
   exact (conj (StoreBank.common _ _ _ _ L E Normal) (StoreRetirement.priority _ _ _ _ L E Normal)).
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
(* Control operands determine nextPC but never the link data. *)
Theorem registers n : (62<=n<=70)%nat ->
 (x mod 128=35 \/ x mod 128=99 \/ PipelineJump.legal x \/
   (GprPositiveLookup.encoding x /\ ((69<=n)%nat -> PipelineIntegerReport.sources s j i x))) ->
 PhysicalEvent.passes st n.
Proof.
 intros B [Store|[Branch|[Jump|[Op Src]]]].
 - exact (PipelineNoWrite.checked _ _ _ _ L N (fun _=>or_introl Store) n B).
 - exact (PipelineNoWrite.checked _ _ _ _ L N (fun _=>or_intror Branch) n B).
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   pose proof (GprOriginCommit.dispatched _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E
     (SharedIssue.consistent _ _ _ _ i P (or_intror (FrontRetired.history _ _ _ _ P N)))) as X.
   fold x in X. rewrite <-X in Jump.
   destruct (PipelineFlow.entry _ _ _ _ L E C) as [T A].
   exact (PipelineLink.registers _ _ _ _ L E N T A Jump n B
      (fun _=>PipelineLinkReturn.producer _ _ _ _ L E N T A Jump)).
 - destruct (le_dec n 68) as [Y|Y].
   + exact (PipelineIntegerReport.controls _ _ _ _ L N E C Op n ltac:(lia)).
   + exact (PipelineIntegerReport.priority_clear _ _ _ _ L N E
       (PipelineIntegerReport.base _ _ _ _ Op (Src ltac:(lia))) C n (or_intror B)).
Qed.
End Step.
End PipelineNormal.
