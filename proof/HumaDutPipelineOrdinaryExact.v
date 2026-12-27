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
Module PipelineOrdinaryExact.
Import Bus.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Definition operation:=word old 89879=0 /\
 (GprPositiveLookup.encoding x \/ PipelineBranch.supported x \/
 StqProtocol.stores (LoadHistory.key x)=true \/ LoadHistory.loads (LoadHistory.key x)=true).
Definition branch:=PipelineBranchRecords.ready env s j /\
 (PipelineBruBusyWitness.collision s j i -> PipelineBranchTarget.target old st i).
Definition store:=PipelineStoreChecker.ready env s j /\ WalkMode.records old st i /\
 (PipelinePulseEvidence.store_fault env s j -> PipelineStoreExact.agree old st i).
Definition load:=PipelineLoadChecker.ready env s j /\ WalkMode.records old st i /\
 (PipelineLoadWrite.value env s j \/
  (PipelineLoadBoundary.supplied env s j /\ ~PipelinePulseFinal.witness env s j)) /\
 (PipelinePulseFinal.witness env s j -> PipelineLoadExact.fields env s j).
Definition agreement:=
 (GprPositiveLookup.encoding x -> PipelineIntegerWalk.ready env s j) /\
 (PipelineBranch.supported x -> branch) /\
 (StqProtocol.stores (LoadHistory.key x)=true -> store) /\
 (LoadHistory.loads (LoadHistory.key x)=true -> load).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Hypothesis I:IrqWinner.admits old.
Lemma stores (F:word old 89879=0) (K:StqProtocol.stores (LoadHistory.key x)=true):
 PhysicalChecker.checked st <-> store.
Proof.
 pose proof (PipelineStoreExact.checker _ _ _ _ L E N0 F I K) as P.
 split.
 - intro C. destruct (proj1 P C) as (D&W&X). exact (conj D (conj W (fun _=>X))).
 - intros [[D U] WQ]. destruct WQ as [W Q].
   destruct (PipelinePulseStore.priority _ _ _ _ L E N0 F I K) as [X|X].
   + exact (proj2 P (conj (conj D U) (conj W (Q X)))).
   + pose proof (proj1 (proj2 X D)) as Ports.
     exact (proj2 (CsrPathExact.all_ports _ _ _ _ L E
       (PipelineStoreChecker.common _ _ _ _ L E N0 F I K D)
       (fun n R=>Ports n ltac:(lia)) (or_introl W)) U).
Qed.
Lemma loads (F:word old 89879=0) (K:LoadHistory.loads (LoadHistory.key x)=true):
 PhysicalChecker.checked st <-> load.
Proof.
 pose proof (PipelineLoadExact.classify _ _ _ _ L E N0 F I K) as P.
 split.
 - intro C. destruct (proj1 P C) as (D&W&G&Q).
   exact (conj D (conj W (conj (or_introl (proj1 (PipelineLoadWriteExact.exact _ _ _ _ L E N0 F I K (proj1 D)) G)) Q))).
 - intros (D&W&G&Q). apply (proj2 P). refine (conj D (conj W (conj _ Q))).
   destruct G as [G|[U X]].
   + exact (proj2 (PipelineLoadWriteExact.exact _ _ _ _ L E N0 F I K (proj1 D)) G).
   + destruct (PipelinePulseLoad.decide _ _ _ _ L E N0 F I K) as [Y|Y];[contradiction|].
     exact (PipelineLoadRecords.data _ _ _ _ L E N0 F I K (proj1 D)
       (PipelinePulseRetire.supplied_all _ _ _ _ L E N0 F I K (proj1 D) Y) U).
Qed.
Theorem checker:operation -> (PhysicalChecker.checked st <-> agreement).
Proof.
 intros [F O].
 assert (A: GprPositiveLookup.encoding x ->
   (PhysicalChecker.checked st <-> PipelineIntegerWalk.ready env s j))
   by (intro K;exact (PipelineIntegerWalk.checker _ _ _ _ L E N0 K F I)).
 assert (B:PipelineBranch.supported x -> (PhysicalChecker.checked st <-> branch))
   by (intro K;exact (PipelineBranchTarget.checker _ _ _ _ L E N0 F I K)).
 split.
 - intro C. exact (conj (fun K=>proj1 (A K) C) (conj (fun K=>proj1 (B K) C)
   (conj (fun K=>proj1 (stores F K) C) (fun K=>proj1 (loads F K) C)))).
 - intros (G&H&U&V). destruct O as [K|[K|[K|K]]].
   + exact (proj2 (A K) (G K)).
   + exact (proj2 (B K) (H K)).
   + exact (proj2 (stores F K) (U K)).
   + exact (proj2 (loads F K) (V K)).
Qed.
End Step.
End PipelineOrdinaryExact.
