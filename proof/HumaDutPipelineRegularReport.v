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
From Huma Require Import HumaDutPipelineTranslated.
From Huma Require Import HumaDutPipelineIntegerWalk HumaDutPipelineBranchRecords
 HumaDutPipelineBranchTarget HumaDutPipelineStoreExact HumaDutPipelineLoadExact
 HumaDutPipelineLoadWriteExact HumaDutPipelineLoadWrite HumaDutPipelineLoadBoundary
 HumaDutPipelineLoadRecords.
From Huma Require Import HumaDutPipelineOrdinaryExact HumaDutPipelineRegular
 HumaDutPipelineFetchReport HumaDutPipelineSv32Store HumaDutPipelineSv32Load
 HumaDutPipelineBruBusyFault HumaDutKnownMismatch HumaDutPipelineLoadFlushBank
 HumaDutPipelineTrapEvent HumaDutCsrIrq HumaDutLdEnable.
Module PipelineRegularReport.
Import Bus.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Definition outputs:=
 (GprPositiveLookup.encoding x -> PipelineIntegerWalk.result env s j) /\
 (PipelineBranch.supported x -> PipelineBruBusyWitness.collision s j i -> PipelineBranchTarget.target old st i) /\
 (StqProtocol.stores (LoadHistory.key x)=true ->
   PipelinePulseEvidence.store_fault env s j -> PipelineStoreExact.agree old st i) /\
 (LoadHistory.loads (LoadHistory.key x)=true ->
   (PipelineLoadWrite.value env s j \/
    (PipelineLoadBoundary.supplied env s j /\ ~PipelinePulseFinal.witness env s j)) /\
   (PipelinePulseFinal.witness env s j -> PipelineLoadExact.fields env s j)).
Definition agreement:=CsrPathExact.required env s j i /\ WalkMode.records old st i /\
 if word old 89879=?0 then outputs else PipelineLoadExact.fields env s j /\ PipelineLoadWrite.value env s j.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Hypothesis I:IrqWinner.admits old.
Hypothesis Arb:CsrIrq.arbitration old st.
Lemma ordinary (F:word old 89879=0) (D:PipelineRegular.decode env s j):
 PhysicalChecker.checked st <-> CsrPathExact.required env s j i /\ WalkMode.records old st i /\ outputs.
Proof.
 assert (N:StqFastTypeQNoA.rv32im s j) by (intros a b X;apply N0;lia).
 pose proof (proj1 (proj2 (PipelineTrapEvent.arbitration _ _ _ _ L E) Arb)) as Port.
 unfold st. rewrite (PipelineOrdinaryExact.checker _ _ _ _ L E N0 I (conj F D)).
 split.
 - intros (G&B&S0&U). split.
   + destruct D as [K|[K|[K|K]]].
     * exact (proj1 (proj2 (G K))).
     * exact (proj2 (KnownMismatch.seip_iff _ _ _ _) (proj1 (proj2 (proj2 (proj1 (B K)))))).
     * exact (proj2 (proj1 (S0 K))).
     * exact (proj2 (proj1 (U K))).
   + split.
     * destruct D as [K|[K|[K|K]]].
       -- exact (proj1 (proj2 (proj2 (G K)))).
       -- exact (proj2 (proj2 (proj2 (proj1 (B K))))).
       -- exact (proj1 (proj2 (S0 K))).
       -- exact (proj1 (proj2 (U K))).
     * exact (conj (fun K=>proj2 (proj2 (proj2 (G K))))
         (conj (fun K=>proj2 (B K)) (conj (fun K=>proj2 (proj2 (S0 K))) (fun K=>proj2 (proj2 (U K)))))).
 - intros (Req&W&G&B&S0&U).
   split;[intro K|split;[intro K|split;intro K]].
   + exact (conj (proj1 (PipelineFetchReport.integer25 _ _ _ _ L E N F I K) Port)
       (conj Req (conj W (G K)))).
   + destruct (proj1 (PipelineBruBusyFault.port _ _ _ _ L E N0 F I K) Port) as [Ft Al].
     exact (conj (conj Ft (conj Al (conj (proj1 (KnownMismatch.seip_iff _ _ _ _) Req) W))) (B K)).
   + exact (conj (conj (proj1 (PipelineSv32Store.store25 _ _ _ _ L E N F I K) Port) Req)
       (conj W (S0 K))).
   + exact (conj (conj (proj1 (PipelineSv32Load.load25 _ _ _ _ L E N F I K) Port) Req)
       (conj W (U K))).
Qed.
Theorem checker:PipelineRegular.operation env s j -> (PhysicalChecker.checked st <-> agreement).
Proof.
 intros [T D]. unfold agreement. destruct (Z.eqb_spec (word old 89879) 0) as [F|W].
 - exact (ordinary F D).
 - unfold st. rewrite (PipelineRegular.recovered _ _ _ _ L E N0 T Arb D W).
   unfold PipelineRegular.recovery,i,old. rewrite (PipelineLoadFlushBank.pin _ _ _ _ L E W). tauto.
Qed.
End Step.
End PipelineRegularReport.
