From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutCsrEvent.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutFrontRetired HumaDutFrontTranslation HumaDutGprOrigin
 HumaDutGprOriginMatch HumaDutStqFastTypeQNoA HumaDutIrqWinner.

From Huma Require Import HumaDutNormalBank HumaDutPipelineLoadReport HumaDutCsrPathExact.
From Huma Require Import HumaDutChecker HumaDutNpcDeepLdFlush.
From Huma Require Import HumaDutPipelineStoreReport HumaDutPipelineStorePorts
 HumaDutPipelineStoreWindow HumaDutPipelineSv32Store HumaDutPipelineFetchReport
 HumaDutStqProtocol HumaDutStqFastTypeStore HumaDutPipelineWidth HumaDutOrdinaryEntry
 HumaDutFrame HumaDutLoadCore HumaDutNpcFetch HumaDutEdgeRetire HumaDutLoadDecode HumaDutSequential
 HumaDutPipelinePassive HumaDutPipelineWalk HumaDutPipelineLoadHazard HumaDutPipelineLoadGuarded.
From Huma Require Import HumaDutPipelineStoreFault HumaDutPipelineDirect HumaDutFaultData
 HumaDutKnownMismatch HumaDutStqStaMode HumaDutPipelineStoreResidency.
From Huma Require Import HumaDutPipelineDualIssue HumaDutPipelineDualInteger
 HumaDutGprPositiveLookup HumaDutPipelineArithmetic HumaDutArithmetic
 HumaDutPipelinePageReport HumaDutPipelineIntegerReport HumaDutPipelineRetry.
Module PipelineDualChecker.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis K:GprPositiveLookup.encoding x.
Definition cases:= PipelineDualIssue.safe s j i \/ PipelineDirect.free s j i x.
Lemma no_data: ~PipelineWalk.access x.
Proof. intros [A|A];destruct K as [O|[O|[[O _]|[O _]]]];congruence. Qed.
Lemma main : OrdinaryEntry.clear old st -> cases ->
 forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
 intros C [D|D].
 - exact (PipelineDualInteger.priority_clear _ _ _ _ L N0 E (or_introl D) (conj C K)).
 - exact (PipelineIntegerReport.priority_clear _ _ _ _ L N E
    (PipelineIntegerReport.base _ _ _ _ K (PipelineDirect.independent _ _ _ _ D)) C).
Qed.
Lemma check : OrdinaryEntry.clear old st -> cases -> FrontTranslation.memory env s j ->
 (PhysicalChecker.checked st <-> ~KnownMismatch.seip env s j i).
Proof.
 intros C D W. rewrite <- KnownMismatch.seip_iff.
 pose proof (Arithmetic.common _ _ _ _ L E (PipelineArithmetic.normal_clear _ _ _ _ L N E (conj C K))) as B.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ P N)) as R.
 exact (CsrPathExact.all_ports _ _ _ _ L E B (main C D)
   (proj2 (FrontTranslation.reduce _ _ _ _ L (or_intror (conj (or_intror R) W))))).
Qed.
Theorem direct:PipelineDirect.entry old -> cases ->
 (PhysicalChecker.checked st <-> ~KnownMismatch.seip env s j i).
Proof.
 intros B D. exact (check (PipelineDirect.clear _ _ _ _ L E N B K) D
  (PipelineDirect.translation _ _ _ _ L E N B (fun A=>False_rect _ (no_data A)))).
Qed.
Theorem direct_no_kill:PipelineDirect.entry old ->
 (forall q u,0<=q<64 -> (8<=u /\ u+12<=j)%nat -> NpcDeepLdFlush.killed (fst(s u)) q=false) ->
 (PhysicalChecker.checked st <-> ~KnownMismatch.seip env s j i).
Proof. intros B H. apply (direct B). left;left;left. exact (PipelineStoreResidency.no_kill _ _ H). Qed.
Theorem direct_draining:PipelineDirect.entry old ->
 (forall l u,(14<=l<18 /\ 8<=u /\ u+12<=j)%nat ->
  exists a,(u<=a<u+8)%nat /\ PipelineRetry.pending (fst(s a)) l=false) ->
 (PhysicalChecker.checked st <-> ~KnownMismatch.seip env s j i).
Proof. intros B H. apply (direct B). left;left;left. exact (PipelineStoreResidency.draining _ _ H). Qed.
Corollary direct_first:PipelineDirect.entry old -> (j<20)%nat ->
 (PhysicalChecker.checked st <-> ~KnownMismatch.seip env s j i).
Proof. intros B J. apply (direct_no_kill B). intros;lia. Qed.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Theorem priority:PipelineFetchReport.accepts old i=true -> cases ->
 forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof. intro A. exact (main (PipelineFetchReport.integer_clear _ _ _ _ L E N F I K A)). Qed.
(* An integer operation never starts a data walk. Its fetch may use either
   page size, and no load/store data-page evidence is required. *)
Theorem translated:PipelineWalk.fetch env s j i -> (PipelineFetchReport.accepts old i=true -> cases) ->
 (PhysicalChecker.checked st <-> PipelineFetchReport.accepts old i=true /\ ~KnownMismatch.seip env s j i).
Proof.
 intros W D.
 assert (M:FrontTranslation.memory env s j).
 { apply (PipelineWalk.memory _ _ _ _ L E N). split;[exact W|]. intros A. contradiction no_data. }
 assert (Q:PipelineFetchReport.accepts old i=true ->
   (PhysicalChecker.checked st <-> ~KnownMismatch.seip env s j i)).
 { intro A. exact (check (PipelineFetchReport.integer_clear _ _ _ _ L E N F I K A) (D A) M). }
 split.
 - intro C. assert (A:PipelineFetchReport.accepts old i=true).
   { apply (proj1 (PipelineFetchReport.integer25 _ _ _ _ L E N F I K)).
     exact (PipelinePageReport.necessary env s j C). }
   exact (conj A (proj1 (Q A) C)).
 - intros [A B]. exact (proj2 (Q A) B).
Qed.
Corollary walk:PipelineWalk.fetch env s j i -> PipelineLoadHazard.clean env s j ->
 (PhysicalChecker.checked st <-> PipelineFetchReport.accepts old i=true /\ ~KnownMismatch.seip env s j i).
Proof.
 intros W H. apply (translated W). intro. left;left. exact (PipelineLoadGuarded.quiet _ _ _ _ L N0 H).
Qed.
End Report.
End PipelineDualChecker.
