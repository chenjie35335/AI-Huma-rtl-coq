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
From Huma Require Import HumaDutPipelineLoadFlushPorts HumaDutPipelineLoadPorts HumaDutLoadFetch HumaDutLoadDecode HumaDutLdTrace.
Module PipelineLoadLocal.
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
Hypothesis I:IrqWinner.admits old.
Hypothesis Arb:CsrIrq.arbitration old st.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.
Lemma kind:RobFlags.kind old i=5.
Proof.
 destruct (Z.eq_dec (word old 89879) 0) as [F|F].
 - exact (proj2 (PipelineLoadPorts.decoded _ _ _ _ L E N F I K)).
 - exact (proj1 (PipelineRegular.classify _ _ _ _ L E N0 T (or_intror (or_intror (or_intror K))) F)).
Qed.
Lemma width:PhysicalEvent.passes st 20.
Proof.
 pose proof (proj1 (PipelineLoadFlushPorts.enabled _ _ _ _ L E N T Arb K)) as Y.
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as Act.
 unfold st. rewrite (PipelineLoadExact.width _ _ _ _ L E Y).
 rewrite (PipelineLoadField.width _ _ _ _ L E N T K).
 pose proof (LoadFetch.fetch _ _ _ _ L Act) as R. fold st i in R.
 fold st in Y. unfold LoadDecode.enabled in Y. apply andb_prop in Y as [Y _]. apply andb_prop in Y as [Y _]. rewrite Y in R.
 fold st. unfold LoadDecode.size,hit. rewrite LoadHistory.canonical,R.
 pose proof (PipelineStoreMasks.raw _ _ _ _ L E N) as W. fold st i x in W. now rewrite W.
Qed.
Theorem checks:
 PhysicalEvent.passes st 17 /\ PhysicalEvent.passes st 18 /\ PhysicalEvent.passes st 20 /\
 (PhysicalEvent.passes st 19 <-> (PipelineImpact.affected env s j ->
 PipelinePulseFinal.witness env s j -> PipelineLoadField.address env s j)) /\
 (forall n,(67<=n<=68)%nat -> PhysicalEvent.passes st n) /\
 (PhysicalEvent.passes st 69 <-> PipelineLoadWrite.value env s j).
Proof.
 split;[exact (PipelineLoadFlushPorts.checker17 _ _ _ _ L E N T Arb K kind)|].
 split;[exact (PipelineLoadFlushPorts.disabled _ _ _ _ L N Arb K)|].
 split;[exact width|]. split.
 - pose proof (PipelineLoadFlushPorts.pair _ _ _ _ L E N T Arb K) as P.
   rewrite (PipelineLoadFieldMapped.simplify _ _ _ _ L E N0 T Arb K) in P.
   split;[intros A _;exact (proj1 P (conj A width))|].
   intro H. exact (proj1 (proj2 P (fun W=>H (PipelineConsumer.load _ _ _ K W) W))).
 - exact (conj (PipelineLoadFlushPorts.registers _ _ _ _ L E N T Arb K kind)
     (PipelineLoadFlushPorts.data _ _ _ _ L E N T Arb K kind)).
Qed.
End Trace.
End PipelineLoadLocal.
