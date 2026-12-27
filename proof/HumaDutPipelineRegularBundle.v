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
From Huma Require Import HumaDutPipelineRegularReport HumaDutPipelineBranchIndependent
 HumaDutPipelineIntegerBundle HumaDutPipelineConsumer HumaDutPipelineDualWitness
 HumaDutPipelineDirect HumaDutPipelineImpact HumaDutMoveRoute HumaDutPipelineDualChecker
 HumaDutPipelineStoreSplit HumaDutPipelineLoadField HumaDutPipelineRetirement.
From Huma Require Import HumaDutPipelineLoadFieldMapped.
From Huma Require Import HumaDutPipelineLoadFlushValue.
From Huma Require Import HumaDutPipelineFiltered HumaDutPipelineLoadBundle HumaDutPipelineStoreBundle HumaDutPipelineBranchRecords HumaDutIrqExact HumaDutPipelineIrqAdmits.
Module PipelineRegularBundle.
Import Bus.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis T:LdEnable.trap old=false.
Definition ports:=forall n,(17<=n<=26 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Definition conditions:=CsrIrq.arbitration old st /\ PipelineFiltered.outputs env s j.
Lemma arbitration:ports -> CsrIrq.arbitration old st.
Proof.
 intro P. exact (proj1 (PipelineTrapEvent.arbitration _ _ _ _ L E)
   (conj (P 25%nat ltac:(lia)) (P 26%nat ltac:(lia)))).
Qed.
Section Normal.
Hypothesis A:CsrIrq.arbitration old st.
Hypothesis F:word old 89879=0.
Let I:=proj1 (IrqExact.presence_iff _ _ _ _ _ L E) (proj1 A).
Let M:=proj1 (PipelineIrqAdmits.exact _) I.
Let P:=proj1 (proj2 (PipelineTrapEvent.arbitration _ _ _ _ L E) A).
Lemma branch (B:PipelineBranch.supported x):ports <->
 (PipelineBruBusyWitness.collision s j i -> PipelineBranchTarget.target old st i).
Proof.
 pose proof (PipelineBranchIndependent.port _ _ _ _ L E N0 B F I P) as Y.
 split;[intros U _;exact (proj1 Y (U 24%nat ltac:(lia)))|].
 intro H. destruct (proj1 (PipelineBruBusyFault.port _ _ _ _ L E N0 F I B) P) as [Ft Al].
 intros n R. destruct (Nat.eq_dec n 24) as [->|C].
 - destruct (PipelineBruBusyWitness.decide s j i) as [D|D].
   + exact (proj2 Y (H D)).
   + exact (PipelineBranchRecords.next _ _ _ _ L E N0 B
       (PipelineBranchRecords.clear _ _ _ _ L E N0 F I B Ft Al) D).
 - destruct (Nat.eq_dec n 25) as [->|Q];[exact P|].
   destruct (Nat.eq_dec n 26) as [->|Z];[exact (proj2 (proj2 (PipelineTrapEvent.arbitration _ _ _ _ L E) A))|].
   exact (proj2 (PipelineTranslatedBranch.facts _ _ _ _ L E N0 F I B Ft Al) n ltac:(lia)).
Qed.
Lemma normal:PipelineRegular.decode env s j -> (ports <-> PipelineFiltered.outputs env s j).
Proof.
 intro D. pose proof (PipelineFiltered.exact _ _ _ _ L E N0 T I A F) as Y.
 split.
 - intro U. apply (proj1 Y). split.
   + intro K. exact (proj2 (proj2 (proj1 (PipelineIntegerBundle.exact _ _ _ _ L E N0 K T) U))).
   + split;[intro B;exact (proj1 (branch B) U)|]. split.
     * intro K. exact (proj2 (proj2 (proj1 (PipelineStoreBundle.exact _ _ _ _ L E N0 T K) U))).
     * intro K. pose proof (proj2 (proj1 (PipelineLoadBundle.exact _ _ _ _ L E N0 T K) U)) as O.
       exact (proj2 (proj2 (proj2 (proj2 Y O))) K).
 - intro O. destruct (proj2 Y O) as (G&B&S0&_).
   destruct D as [K|[K|[K|K]]].
   + exact (proj2 (PipelineIntegerBundle.exact _ _ _ _ L E N0 K T)
      (conj M (conj (proj1 (PipelineFetchReport.integer25 _ _ _ _ L E N F I K) P) (G K)))).
   + exact (proj2 (branch K) (B K)).
   + exact (proj2 (PipelineStoreBundle.exact _ _ _ _ L E N0 T K)
      (conj M (conj (proj1 (PipelineSv32Store.store25 _ _ _ _ L E N F I K) P) (S0 K)))).
   + exact (proj2 (PipelineLoadBundle.exact _ _ _ _ L E N0 T K) (conj A O)).
Qed.
End Normal.
Theorem exact:PipelineRegular.decode env s j -> (ports <-> conditions).
Proof.
 intro D. destruct (Z.eq_dec (word old 89879) 0) as [F|F].
 - split.
   + intro U. exact (conj (arbitration U) (proj1 (normal (arbitration U) F D) U)).
   + intros [A O]. exact (proj2 (normal A F D) O).
 - exact (PipelineLoadBundle.exact _ _ _ _ L E N0 T
      (proj2 (PipelineRegular.classify _ _ _ _ L E N0 T D F))).
Qed.
End Trace.
End PipelineRegularBundle.
