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
From Huma Require Import HumaDutFrame.
Import Frame.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore.

Import LoadLogic.
From Huma Require Import HumaDutCsrIrq HumaDutReadRoute.

From Huma Require Import HumaDutEdgeRetire.

From Huma Require Import HumaDutCsrEvent HumaDutNpcEvent HumaDutEdge HumaDutPriority.
From Huma Require Import HumaDutPipelineAlignment HumaDutPipelineDirect HumaDutIrqWinner
 HumaDutIrqExact HumaDutLdEnable HumaDutOrdinaryEntry HumaDutStqFastTypeQNoA
 HumaDutStqProtocol HumaDutLoadHistory HumaDutStqStaMode HumaDutFaultData
 HumaDutGprOriginMatch HumaDutGprOrigin HumaDutPipelineStore HumaDutChecker HumaDutKnownMismatch.
From Huma Require Import HumaDutPipelineBruBusyMemory HumaDutPipelineBruBusyEcall
 HumaDutPipelineBruBusySystem HumaDutSeqFault HumaDutFaultVector HumaDutFaultFetch
 HumaDutLoadFetch HumaDutSequential HumaDutFetchLine HumaDutNpcFetch HumaDutPipelineBranch
 HumaDutPipelineWidth HumaDutPipelineStoreFault HumaDutPipelineBruBusyChecker
 HumaDutPipelineWalk HumaDutFaultPage HumaDutFetchValid HumaDutFrontRetired HumaDutFrontTranslation.
Module PipelineBruBusyFault.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis B:PipelineBranch.supported x.
Definition aligned:=word st 215646=0.
Theorem clear : word st 99521=0 <-> NpcFetch.fetched st=true /\ aligned.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as A.
 pose proof (proj2 (OrdinaryEntry.quiet _ _ _ _ L E F I)) as IRQ.
 split.
 - intro V. exact (conj (NpcFetch.page_checked d st H A IRQ V) (SeqFault.no_align_fault d st H V)).
 - intros [V Al].
   destruct (FaultFetch.clear d st H A IRQ V) as (Acc & P & Q).
   pose proof (LoadFetch.fetch _ _ _ _ L A) as R. fold st i in R. rewrite Acc in R.
   pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as J.
   unfold st,i in R. rewrite (FetchLine.previous _ _ _ _ _ L J),(Sequential.instruction _ _ _ _ _ (DutEdge.previous _ _ _ _ L) J) in R.
   assert (K:PipelineBranch.supported (word st 209152)).
   { unfold st. rewrite R,<- (proj2 (PipelineWidth.instruction _ _ _ _ L N E)). exact B. }
   destruct (PipelineBruBusyMemory.clear d st H K) as (M & U & X & Y).
   destruct (PipelineBruBusyEcall.clear d st H K) as (Z & S0 & T & D).
   exact (FaultVector.clear d st H M U P Z S0 T X Y D (PipelineBruBusySystem.clear d st H K) Q Al).
Qed.
Theorem port : PhysicalEvent.passes st 25 <-> NpcFetch.fetched st=true /\ aligned.
Proof. exact (iff_trans (PipelineStoreFault.ordinary _ _ _ _ L E F I) clear). Qed.
Lemma necessary : PhysicalChecker.checked st -> NpcFetch.fetched st=true /\ aligned.
Proof.
 intro A. apply (proj1 port). unfold PhysicalChecker.checked in A.
 apply Forall_concat in A. exact (proj1 (Forall_nth _ _) A 25%nat [] ltac:(vm_compute;lia)).
Qed.
Hypothesis D:PipelineBruBusyChecker.sources s j x.
Theorem direct : PipelineDirect.direct old ->
 (PhysicalChecker.checked st <-> aligned /\ ~KnownMismatch.seip env s j i).
Proof.
 intro M. pose proof (PipelineDirect.fetched _ _ _ _ L (conj F (conj I M))) as Ft.
 assert (A:aligned -> (PhysicalChecker.checked st <-> ~KnownMismatch.seip env s j i)).
 { intro Al. exact (PipelineBruBusyChecker.direct _ _ _ _ L E N0
    (conj F (conj I (proj2 clear (conj Ft Al)))) B D M). }
 split.
 - intro C. pose proof (proj2 (necessary C)) as Al. exact (conj Al (proj1 (A Al) C)).
 - intros [Al Z]. exact (proj2 (A Al) Z).
Qed.
Theorem walk : PipelineWalk.fetch env s j i ->
 (PhysicalChecker.checked st <-> FetchValid.fault old i=false /\ aligned /\ ~KnownMismatch.seip env s j i).
Proof.
 intro W. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ P N)) as R.
 pose proof (PipelineBruBusyChecker.translated _ _ _ _ L E N0 B W) as Tr.
 pose proof (FaultPage.accepted _ _ _ _ L E (proj2 (FrontTranslation.reduce _ _ _ _ L
    (or_intror (conj (or_intror R) Tr))))) as Ft.
 fold st old i in Ft.
 assert (A:NpcFetch.fetched st=true /\ aligned -> (PhysicalChecker.checked st <-> ~KnownMismatch.seip env s j i)).
 { intro Al. exact (PipelineBruBusyChecker.walk _ _ _ _ L E N0
    (conj F (conj I (proj2 clear Al))) B D W). }
 split.
 - intro C. pose proof (necessary C) as Y. pose proof (proj1 Y) as X.
   rewrite Ft,negb_true_iff in X. exact (conj X (conj (proj2 Y) (proj1 (A Y) C))).
 - intros [X [Al Z]]. rewrite X in Ft. exact (proj2 (A (conj Ft Al)) Z).
Qed.
End Run.
End PipelineBruBusyFault.
