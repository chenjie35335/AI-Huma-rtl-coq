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
From Huma Require Import HumaDutPipelineLoadLocal HumaDutPipelineFiltered HumaDutPipelineLoadFlushNext
 HumaDutPipelineGprReverse HumaDutGprData HumaDutPipelineWidth HumaDutIrqExact.
From Huma Require Import HumaDutPipelineLoadOffsetHit.
From Huma Require Import HumaDutPipelineLoadDeliveryExact HumaDutPipelineLoadFlushValue.
Module PipelineLoadBundle.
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
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.
Definition ports:=forall n,(17<=n<=26 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Definition conditions:=CsrIrq.arbitration old st /\ PipelineFiltered.outputs env s j.
Section Selected.
Hypothesis Arb:CsrIrq.arbitration old st.
Let I:=proj1 (IrqExact.presence_iff _ _ _ _ _ L E) (proj1 Arb).
Let R:=PipelineLoadLocal.kind _ _ _ _ L E N0 T I K.
Lemma controls n:(17<=n<=26 \/ 62<=n<=68)%nat -> n<>19%nat -> PhysicalEvent.passes st n.
Proof.
 intros B C. destruct (PipelineLoadLocal.checks _ _ _ _ L E N0 T I Arb K) as (A&D&W&_&G&_).
 destruct (proj2 (PipelineTrapEvent.arbitration _ _ _ _ L E) Arb) as [P Q].
 destruct (le_dec 67 n);[exact (G n ltac:(lia))|].
 destruct (le_dec 62 n);[exact (PipelineWidth.sources _ _ _ _ L N n ltac:(lia))|].
 destruct (le_dec 25 n).
 { assert (n=25 \/ n=26)%nat as [->| ->] by lia;assumption. }
 destruct (Nat.eq_dec n 24) as [->|Y].
 { exact (PipelineLoadFlushNext.next _ _ _ _ L E N T Arb K R). }
 destruct (le_dec 21 n);[exact (PipelineLoadFlushPorts.suppressed _ _ _ _ L E N T Arb K n ltac:(lia))|].
 assert (n=17 \/ n=18 \/ n=20)%nat as [->|[->| ->]] by lia;assumption.
Qed.
Lemma payload:PhysicalEvent.passes st 19 /\ PhysicalEvent.passes st 69 <->
 PipelineFiltered.outputs env s j.
Proof.
 rewrite <-(PipelineFiltered.load _ _ _ _ L E N0 T Arb K).
 pose proof (PipelineLoadFlushPorts.pair _ _ _ _ L E N T Arb K) as P.
 pose proof (PipelineLoadFlushPorts.data _ _ _ _ L E N T Arb K R) as D.
 pose proof (PipelineLoadLocal.width _ _ _ _ L E N0 T Arb K) as W.
 split.
 - intros [A V]. exact (conj (proj1 P (conj A W)) (proj1 D V)).
 - intros [A V]. exact (conj (proj1 (proj2 P A)) (proj2 D V)).
Qed.
End Selected.
Theorem exact:ports <-> conditions.
Proof.
 split.
 - intro P. pose proof (proj1 (PipelineTrapEvent.arbitration _ _ _ _ L E)
     (conj (P 25%nat ltac:(lia)) (P 26%nat ltac:(lia)))) as A.
   exact (conj A (proj1 (payload A) (conj (P 19%nat ltac:(lia)) (P 69%nat ltac:(lia))))).
 - intros [A O] n B. destruct (proj2 (payload A) O) as [Y V].
   destruct (Nat.eq_dec n 19) as [->|C];[exact Y|].
   destruct (le_dec 69 n).
   + exact (GprData.on_trace _ _ _ _ n L ltac:(lia) (fun _=>PipelineGprReverse.needs _ _ _ _ L E V)).
   + exact (controls A n ltac:(lia) C).
Qed.
Theorem supplied:CsrIrq.arbitration old st -> PipelineLoadBoundary.supplied env s j ->
 ~PipelineFiltered.dependent env s j -> ports.
Proof.
 intros A S H. apply (proj2 exact). split;[exact A|]. split.
 - intros _. apply (PipelineLoadDeliveryExact.necessary _ _ _ _ L E N0 T A K).
   apply (PipelineLoadFlushValue.value _ _ _ _ L E N0 T A K S).
   intro W. exact (H (PipelineFiltered.exposed _ _ _ K W)).
 - intro U. contradiction.
Qed.
Theorem direct:CsrIrq.arbitration old st -> PipelineLoadOffsetHit.direct env s j ->
 ~PipelineFiltered.dependent env s j -> ports.
Proof.
 intros A D. exact (supplied A (PipelineLoadOffsetHit.supplied _ _ _ _ L E N T K D)).
Qed.
End Trace.
End PipelineLoadBundle.
