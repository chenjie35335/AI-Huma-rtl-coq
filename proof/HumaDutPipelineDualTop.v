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
From Huma Require Import HumaDutPipelineDualChecker HumaDutCheckerOnly HumaDutRefinement
 HumaDutGprCommit HumaDutGprPositive HumaDutStqFastTypeRetire HumaDutResultRd HumaDutFaultPage
 HumaDutStqFastTypeNormal HumaDutStqFastOrigin HumaDutSqNextReplay HumaDutLdEnable
 HumaDutNpc HumaDutFenceNextFetch HumaDutNpcDeepJalRecNext HumaDutPipelineDualWitness.
Module PipelineDualTop.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Definition ready := PipelineArithmetic.decoded env s j /\ FrontTranslation.memory env s j /\
 PipelineDualChecker.cases env s j.
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis R:ready.
Lemma normal:Arithmetic.normal env s j i.
Proof. exact (PipelineArithmetic.normal_clear _ _ _ _ L N E (proj1 R)). Qed.
Lemma data:Arithmetic.value_ok env s j i.
Proof.
 destruct R as [C [_ [D|D]]].
 - exact (PipelineDualInteger.value_clear _ _ _ _ L N0 E (or_introl D) C).
 - exact (PipelineIntegerReport.value_clear _ _ _ _ L N E
     (PipelineIntegerReport.base _ _ _ _ (proj2 C) (PipelineDirect.independent _ _ _ _ D)) (proj1 C)).
Qed.
Lemma walk:Refinement.translation env s j i.
Proof.
 pose proof (FrontRetired.active _ _ _ _ L E
   (FrontRetired.history _ _ _ _ (DutEdge.previous _ _ _ _ L) N)) as A.
 exact (proj2 (FrontTranslation.reduce _ _ _ _ L (or_intror (conj (or_intror A) (proj1 (proj2 R)))))).
Qed.
Theorem pipeline:~KnownMismatch.seip env s j i -> CheckerOnly.pipeline env s j i.
Proof.
 intro S0. destruct (proj1 R) as [[F [I A]] K].
 refine (conj F (conj I (conj N (conj (proj1 (proj2 R))
   (conj (proj2 (KnownMismatch.seip_iff _ _ _ _) S0) _))))).
 right. split;[exact K|]. split;[|right;right;left;exact data].
 apply (proj1 (FaultPage.arithmetic _ _ _ _ L E walk (proj2 (OrdinaryEntry.quiet _ _ _ _ L E F I))
   (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 normal)))))))).
 exact A.
Qed.
Theorem commit:GprCommit.contract s j i.
Proof.
 destruct (Arithmetic.facts _ _ _ _ L E normal) as (_&Acc&M&_).
 destruct normal as (T&X&Y&_&_&_&_).
 pose proof (StqFastTypeRetire.clean _ _ _ _ _ L (proj1 (Slots.on_trace _ _ _ _ L)) E T) as F.
 apply orb_false_iff in T as [A B].
 change (word st 208728=0) in X. change (word st 99521=0) in Y.
 assert (Tr:ResultRd.trapped st=false) by (unfold ResultRd.trapped,LoadLogic.flag;now rewrite X,Y).
 apply (proj2 (GprPositive.reduce _ _ _ _ L E M
  (conj F (conj A (conj Tr Acc))) (proj2 (proj1 R)))).
 pose proof data as V. unfold Arithmetic.value_ok in V. cbv zeta in V.
 rewrite (proj2 (PipelineWidth.instruction _ _ _ _ L N E)). exact V.
Qed.
Lemma memory:StqFastOrigin.contract env s j i.
Proof.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 pose proof (proj2 (Arithmetic.controls _ _ _ _ L E normal)) as U.
 destruct (Arithmetic.facts _ _ _ _ L E normal) as (_&_&_&D).
 destruct normal as (T & _ & _ & _ & _ & Op & _ & K).
 pose proof (StqFastTypeNormal.exact_codes _ _ _ _ i L I E T K) as [S0 L0].
 fold i in D. rewrite D in S0,L0.
 pose proof (Arithmetic.code _ Op) as A. fold i in A. unfold Arithmetic.alu in A.
 assert (P:fst (SqNextReplay.selected s j i)<>6) by (rewrite S0;lia).
 assert (B:fst (SqNextReplay.selected s j i)<>5) by (rewrite L0;lia).
 change (Npc.ty old i<>18) in U.
 pose proof (proj1 (SqNextReplay.event _ _ _ _ i L E)) as Eq. fold old in Eq.
 rewrite Eq in U.
 unfold StqFastOrigin.contract. cbv zeta. fold i in D. rewrite D.
 destruct (Arithmetic.idle _ Op) as [R1 W]. fold i in R1,W.
 rewrite R1,W,(proj2 (Z.eqb_neq _ _) B),(proj2 (Z.eqb_neq _ _) P).
 split;[split;[reflexivity|contradiction]|].
 split;[split;[reflexivity|contradiction]|contradiction].
Qed.
Definition remaining := FenceFetch.alignment old st i /\ Refinement.bank env s j old st i /\
 NpcDeepJalRecNext.paths env s j old st i.
Theorem contract:remaining -> Refinement.contract env s j i.
Proof.
 intros (F&B&P).
 split.
 - intro. exact (conj (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 normal))))))) (conj walk F)).
 - exact (conj B (conj P (conj (or_intror (or_introl commit)) (fun _ _=>memory)))).
Qed.
End Step.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Theorem requirements:
 (Priority.event (env j) (env(S j)) old i -> ready env s j /\ ~KnownMismatch.seip env s j i) ->
 CheckerOnly.requirements env s (S j).
Proof.
 intros D t Eq. injection Eq as ->. intros Warm st a E P. destruct (D E) as [R S0].
 right;right;left;right. exact (pipeline _ _ _ _ L N0 E R S0).
Qed.
Theorem prepared:
 (Priority.event (env j) (env(S j)) old i -> ready env s j /\ remaining env s j) ->
 Refinement.prepared env s (S j).
Proof.
 intros D _ t Eq. injection Eq as ->. intros st a E P Y. destruct (D E) as [R B].
 right;right. exact (contract _ _ _ _ L N0 E R B).
Qed.
End Step.
End PipelineDualTop.
