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
From Huma Require Import HumaDutPipelineFlushOwner HumaDutPipelineFlushCause HumaDutPipelineFlushDecode
 HumaDutPipelineLoadFlushBank HumaDutPipelineLoadFlushNext HumaDutPipelineLoadFlushPorts
 HumaDutPipelineOrdinaryExact HumaDutPipelineWalkContract HumaDutPipelineZicsrWalk
 HumaDutPipelineGprReverse HumaDutGprData HumaDutPipelineWidth HumaDutPipelineTrapEvent.
Module PipelineRegular.
Import Bus.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Definition decode:=GprPositiveLookup.encoding x \/ PipelineBranch.supported x \/
 StqProtocol.stores (LoadHistory.key x)=true \/ LoadHistory.loads (LoadHistory.key x)=true.
Definition operation:=LdEnable.trap old=false /\ decode.
Definition recovery:=WalkMode.records old st i /\ Seip.stable (env j) old /\
 PipelineLoadExact.fields env s j /\ PipelineLoadWrite.value env s j.
Definition agreement:=if word old 89879=?0 then PipelineOrdinaryExact.agreement env s j else recovery.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m H=>N0 t m (Nat.lt_trans _ _ _ H (Nat.lt_succ_diag_r j)).
Hypothesis T:LdEnable.trap old=false.
Lemma classify:decode -> word old 89879<>0 ->
 RobFlags.kind old i=5 /\ LoadHistory.loads (LoadHistory.key x)=true.
Proof.
 intros D W.
 assert (O:PipelineFlushDecode.ordinary x).
 { destruct D as [A|[[B _]|C]];[now left|right;now left|right;now right]. }
 destruct (PipelineFlushDecode.kind _ _ _ _ L E T O) as (A&B&C&D0&G&H&M).
 destruct (proj1 (orb_false_iff _ _) T) as [Y Z].
 destruct (PipelineFlushCause.event _ _ _ _ _ L E Y Z W) as [_ U].
 unfold PipelineFlushCause.serial in U. fold old i in A,B,C,D0,G,H,M,U.
 assert (P:RobFlags.on old i 5=true) by tauto.
 destruct (PipelineFlushOwner.event _ _ _ _ _ L E N (proj1 (Slots.on_trace _ _ _ _ L)) P) as [R|R].
 - exact (conj R (M R)).
 - contradiction.
Qed.
Lemma store_quiet:StqProtocol.stores (LoadHistory.key x)=true -> word old 89879=0.
Proof.
 intro K. destruct (Z.eq_dec (word old 89879) 0) as [R|R];[exact R|].
 pose proof (proj2 (classify (or_intror (or_intror (or_introl K))) R)) as Y.
 pose proof (StqFastTypeStore.load_opcode _ Y). pose proof (StqFastTypeStore.store_opcode _ K). lia.
Qed.
Lemma recovered:CsrIrq.arbitration old st -> decode -> word old 89879<>0 ->
 (PhysicalChecker.checked st <-> recovery).
Proof.
 intros Arb D W. destruct (classify D W) as [R K].
 pose proof (PipelineLoadFlushBank.all _ _ _ _ L E N T Arb K R W) as B.
 pose proof (PipelineLoadFlushPorts.pair _ _ _ _ L E N T Arb K) as Pair.
 pose proof (PipelineLoadFlushPorts.data _ _ _ _ L E N T Arb K R) as Value.
 pose proof (PipelineZicsrWalk.bridge _ _ _ _ L E Arb (proj1 (proj1 (orb_false_iff _ _) T))) as Walk.
 split.
 - intro C. refine (conj (proj1 Walk _) (conj (proj1 B _) (conj (proj1 Pair _) (proj1 Value _)))).
   + apply (PipelineWalkContract.reverse _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E)).
     intros n H. exact (PipelineStable.checker_port _ n C ltac:(lia)).
   + intros n H. exact (PipelineStable.checker_port _ n C ltac:(lia)).
   + split;[exact (PipelineStable.checker_port _ 19%nat C ltac:(lia))|exact (PipelineStable.checker_port _ 20%nat C ltac:(lia))].
   + exact (PipelineStable.checker_port _ 69%nat C ltac:(lia)).
 - intros (Tr&G&F&V). apply (PhysicalChecker.assemble _ _ _ _ L). intro Ev.
   refine (conj (proj1 (PipelineWidth.instruction _ _ _ _ L N E))
     (conj (proj2 Walk Tr) (conj (PipelineLoadFlushPorts.fence _ _ _ _ L E N K) _))).
   intros n H. destruct (le_dec 67 n).
   { destruct (le_dec 69 n).
     - exact (GprData.on_trace _ _ _ _ n L ltac:(lia) (fun _=>PipelineGprReverse.needs _ _ _ _ L E (proj2 Value V))).
     - exact (PipelineLoadFlushPorts.registers _ _ _ _ L E N T Arb K R n ltac:(lia)). }
   destruct (le_dec 26 n);[exact (proj2 B G n ltac:(lia))|].
   destruct (Nat.eq_dec n 25) as [->|H25].
   { exact (proj1 (proj2 (PipelineTrapEvent.arbitration _ _ _ _ L E) Arb)). }
   destruct (Nat.eq_dec n 24) as [->|H24].
   { exact (PipelineLoadFlushNext.next _ _ _ _ L E N T Arb K R). }
   destruct (le_dec 21 n);[exact (PipelineLoadFlushPorts.suppressed _ _ _ _ L E N T Arb K n ltac:(lia))|].
   destruct (proj2 Pair F) as [P Q].
   assert (n=17 \/ n=18 \/ n=19 \/ n=20)%nat as [->|[->|[->| ->]]] by lia.
   + exact (PipelineLoadFlushPorts.checker17 _ _ _ _ L E N T Arb K R).
   + exact (PipelineLoadFlushPorts.disabled _ _ _ _ L N Arb K).
   + exact P.
   + exact Q.
Qed.
End Step.
End PipelineRegular.
