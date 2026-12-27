From Coq Require Import List ZArith Bool Lia PrimString Permutation.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs declsVModuleDecl.

From Huma Require Import HumaDutEnvironment HumaDutRefinement HumaDutValidation
 HumaDutCheckerOnly HumaDutChecker.
From Huma Require Import HumaDutPipelineDualChecker HumaDutPipelineBruBusyFault
 HumaDutPipelineBruBusyChecker HumaDutPipelineMemoryChecker HumaDutPipelinePulseEvidence
 HumaDutPipelinePulseFinal HumaDutPipelinePulseStore HumaDutPipelineIrqTarget
 HumaDutPipelineDirect HumaDutPipelineBranch HumaDutPipelineWalk HumaDutPipelineFetchReport
 HumaDutPipelineLoadChecker HumaDutPipelineLoadChosen HumaDutPipelineLoadReport HumaDutPipelineStoreReport
 HumaDutKnownMismatch HumaDutGprPositiveLookup HumaDutStqFastTypeQNoA HumaDutStqProtocol
 HumaDutLoadHistory HumaDutGprOrigin HumaDutGprOriginMatch HumaDutSlots HumaDutPriority
 HumaDutBus HumaDutIrqWinner HumaDutFaultData HumaDutFetchValid HumaDutCsrEvent
 HumaDutTrapNextAdmits HumaDutTrapNextVector HumaDutTrapNextEpc HumaDutSeip
 HumaDutSafety HumaDutEdge HumaDutFrame HumaDutWbRobRetained HumaDutResetFifthSafe.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutPipelineTrapTop HumaDutStqStaMode HumaDutReadTrace
 HumaDutEdgeRetire HumaDutRetirement HumaDutPipelineStoreChecker.
From Huma Require Import HumaDutCsrIrq.
From Huma Require Import HumaDutPipelineClosure HumaDutPipelineEpochScan HumaDutPipelineLoadHazard
 HumaDutPipelineStoreWindow HumaDutPipelineStoreResidency HumaDutPipelineLoadGuarded
 HumaDutCsrPathCommand HumaDutRobDoneSpan HumaDutPipelineLoadEqual HumaDutPipelineEpochService.
From Huma Require Import HumaDutLoadCore HumaDutStqFastTypeStore HumaDutNpcDeepVector.
Import LoadLogic.
From Huma Require Import HumaDutPipelineRetirement HumaDutPipelineBruBusyStable
 HumaDutPipelineLoadCommon HumaDutPipelinePassive HumaDutNormalBank HumaDutSequential
 HumaDutPipelineSv32Store HumaDutPipelineStoreMasks HumaDutPipelineStoreStrobe
 HumaDutStqFastTypeQBSingleChecker HumaDutPipelineStoreFault HumaDutPipelineIntegerReport
 HumaDutPipelineArithmetic HumaDutArithmetic HumaDutFrontTranslation HumaDutFrontRetired
 HumaDutWalkNextMode HumaDutCsrPathExact.
From Huma Require Import HumaDutNpcDeepRob.
From Huma Require Import HumaDutWalkNextBareFtq HumaDutPipelineFtqFault HumaDutMatchDiagVa HumaDutMatchDiagJoint
 HumaDutStqFastTypeRetire HumaDutRobFlags HumaDutOrdinaryEntry HumaDutFaultPage
 HumaDutNpcFetch HumaDutPipelineSv32Load HumaDutPipelineDualWitness HumaDutPipelineConsumer
 HumaDutPipelinePulseLoad HumaDutPipelinePulseRetire HumaDutPipelineLoadWindow
 HumaDutPipelineStable HumaDutPipelineBruBusyWitness.
From Huma Require Import HumaDutPipelineTranslatedBranch HumaDutPipelineTranslatedLoad HumaDutLdEnable.
From Huma Require Import HumaDutPipelineMajorRetired HumaDutPipelineFetchDirect HumaDutPipelineFetchExact
 HumaDutPipelineTrapStepRecords HumaDutPtwNextLineRecords HumaDutWalkNextPa HumaDutPipelineBranchOdd.
From Huma Require Import HumaDutPipelineFetchClean HumaDutPtwNextPage HumaDutPtwNextQuery
 HumaDutWalkNext HumaDutPipelineSyncFetch HumaDutPipelineSyncPf HumaDutStqStaMode.
Module PipelineFetchPage.
Import Bus PtwPage PtwQuery.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let tag:=word old 89888.
Definition matches:=page old i=expected old i.
Definition fetch:=PtwLineRecords.enabled old=true ->
 PipelineFetchReport.accepts old i=true /\ PipelineTrapStepRecords.levels old i /\ matches.
Definition tail:=if LdEnable.trap old then True else fetch /\ PipelineMajorRetired.data env s j.
Definition sync:= (PtwLineRecords.enabled old=true ->
 PipelineFetchReport.accepts old i=negb (tag=?64) /\ PipelineTrapStepRecords.levels old i /\ (tag<>64 -> matches)) /\
 (StqStaMode.direct old=false -> PipelineSyncFetch.data env s j).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Lemma exact_pa:WalkPa.physical old i=PipelineFetchExact.translated old i <-> matches.
Proof.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as B. fold i in B.
 assert (U:WalkFtq.guards old i).
 { intros n R. exact (PipelineFtqFault.ports _ _ _ _ (DutEdge.previous _ _ _ _ L) N i B n ltac:(lia)). }
 destruct (WalkFtq.aligned _ _ _ _ L E U) as [V G]. fold old i in V,G.
 assert (A:PipelineFetchExact.translated old i=parts (expected old i) (WalkPa.va old i) 20 12).
 { unfold PipelineFetchExact.translated,expected,translate,PipelineFetchReport.root,PipelineFetchReport.child.
   cbv zeta. replace (HumaDutCapture.Capture.prior old i HumaDutSlotsBank0.pc HumaDutCapture0.pc_in) with (WalkPa.va old i) by exact V. destruct (HumaWalkChecker.dut_descend _).
   - apply low;lia.
   - symmetry. apply big;[exact (bitSlice_bounds 20 30 _)|exact G]. }
 assert (D:0<=expected old i<2^20).
 { unfold expected,translate. destruct (HumaWalkChecker.dut_descend _).
   - exact (bitSlice_bounds 10 30 _).
   - rewrite (parts_add _ _ 10 10 ltac:(lia) ltac:(lia) (bitSlice_bounds 20 30 _) (bitSlice_bounds 12 22 _)).
     pose proof (bitSlice_bounds 20 30 (bitSlice (WalkNext.fetch old i) 32 64)).
     pose proof (bitSlice_bounds 12 22 (WalkPa.base old i)). change (2^Z.max 0 (30-20)) with 1024 in H. change (2^Z.max 0 (22-12)) with 1024 in H0. change (2^10) with 1024. change (2^20) with 1048576. lia. }
 rewrite A. unfold WalkPa.physical,matches,page.
 rewrite <-!(low _ (WalkPa.va old i) 20 12 ltac:(lia)).
 rewrite (parts_add _ _ 20 12 ltac:(lia) ltac:(lia) (bitSlice_bounds 395 415 _) (bitSlice_bounds 0 12 _)),
   (parts_add _ _ 20 12 ltac:(lia) ltac:(lia) D (bitSlice_bounds 0 12 _)). lia.
Qed.
Lemma regular:PipelineFetchClean.tail env s j <-> tail.
Proof.
 unfold PipelineFetchClean.tail,tail,fetch,PipelineFetchClean.fetch. fold old i.
 destruct (LdEnable.trap old);[reflexivity|]. rewrite exact_pa. reflexivity.
Qed.
Lemma synchronous:PipelineSyncPf.tail env s j <-> sync.
Proof.
 unfold PipelineSyncPf.tail,PipelineSyncFetch.fetch,sync. fold old i tag.
 rewrite exact_pa. reflexivity.
Qed.
End Trace.
End PipelineFetchPage.
