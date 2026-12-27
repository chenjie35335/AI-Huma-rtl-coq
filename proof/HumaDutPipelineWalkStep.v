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
Module PipelineWalkStep.
Import Bus Frame PipelineClosure PipelineRetirement.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:selected env s j.
Hypothesis C:PipelineTranslated.context env s j.
Let N0:=proj1 (proj1 C).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Let F:=proj1 (proj2 (proj1 C)).
Let I:=proj2 (proj2 (proj1 C)).
Let W:=proj1 (proj2 C).
Let Op:=proj1 (proj2 (proj2 C)).
Let G:=proj2 (proj2 (proj2 C)).
Let Mem:=PipelineWalk.memory _ _ _ _ L E N W.
Let Ft:=PipelineTranslated.fetched env s j init L E N0 F I W.
Let Ac:=PipelineTranslated.accepts env s j init L E N0 F I W.
Let Ex:=PipelineTranslated.exclusions env s j init L E F I G.
Let Z:=proj1 Ex.
Let Bank:=proj2 (KnownMismatch.seip_iff env s j i) Z.
Let Al:=proj2 (proj2 Ex).
Lemma independent_step:independent env s j=true -> PhysicalChecker.checked st.
Proof.
 intro U. destruct Op as [K|[K|[[K D]|[K [D H]]]]].
 - exact (proj2 (PipelineDualChecker.translated _ _ _ _ L E N0 K F I (proj1 W)
    (fun _=>arithmetic_source _ _ _ (or_intror U))) (conj Ac Z)).
 - exact (proj2 (PipelineBruBusyFault.walk _ _ _ _ L E N0 F I K
    (branch_source _ _ _ (or_intror U) K) (proj1 W))
    (conj (PipelineTranslated.fault env s j init L E N0 F I) (conj (proj1 (proj2 Ex) K) Z))).
 - assert (Q:PipelineStoreChecker.cases env s j).
   { right. unfold independent in U;cbv zeta in U. fold x in U.
     rewrite (StqFastTypeStore.store_opcode _ K) in U.
     change ((bitSlice x 15 20 =? 0) && (bitSlice x 20 25 =? 0)=true) in U.
     now rewrite andb_true_iff,!Z.eqb_eq in U. }
   exact (proj2 (PipelineStoreChecker.checker _ _ _ _ L E N0 F I K (fun _=>conj Q Mem))
     (conj (conj Ac (conj (Al (or_introl K)) D)) Bank)).
 - assert (Q:PipelineMemoryChecker.sources env s j).
   { right. unfold independent in U;cbv zeta in U. fold x in U.
     rewrite (StqFastTypeStore.load_opcode _ K) in U. now apply Z.eqb_eq. }
   pose proof (Al (or_intror K)) as A.
   exact (proj2 (PipelineMemoryChecker.load _ _ _ _ L E N0 F I K Q (fun _=>conj (H A) Mem))
     (conj (conj Ac (conj A D)) Bank)).
Qed.
Lemma classify:PhysicalChecker.checked st \/ PipelineConsumer.stale env s j \/ PipelineConsumer.wrap env s j.
Proof.
 destruct Op as [K|[K|[[K D]|[K [D H]]]]].
 - destruct (PipelineDualWitness.decide s j i) as [Y|Y].
   + right. exact (PipelineConsumer.arithmetic _ _ _ _ L N0 (PipelineDualWitness.refine_collision _ _ _ _ L E N0 Y)).
   + left. exact (proj2 (PipelineDualChecker.translated _ _ _ _ L E N0 K F I (proj1 W)
     (fun _=>or_introl (or_intror (proj2 (PipelineDualWitness.exact_test _ _ _) Y)))) (conj Ac Z)).
 - destruct (PipelineTranslatedBranch.classify _ _ _ _ L E N0 F I K Ft (proj1 W) (proj1 (proj2 Ex) K) Z)
    as [B|B];[now left|right]. exact (PipelineConsumer.control _ _ _ _ L N0 B).
 - destruct (PipelinePulseStore.classify _ _ _ _ L E N0 F I K W) as [Y|Y].
   + right. exact (PipelineConsumer.store _ _ _ K Y).
   + left. exact (proj1 (proj2 Y (conj (conj Ac (conj (Al (or_introl K)) D)) Z))).
 - destruct (PipelinePulseLoad.decide _ _ _ _ L E N0 F I K) as [Y|Y].
   + right. exact (PipelineConsumer.load _ _ _ K Y).
   + left. pose proof (Al (or_intror K)) as A.
     assert (S0:PipelineLoadReport.safe env s j) by exact (conj Ac (conj A D)).
     pose proof (PipelinePulseRetire.supplied_all _ _ _ _ L E N0 F I K S0 Y) as Q.
     apply (proj2 (PipelineLoadChecker.checker _ _ _ _ L E N F I K
       (fun _=>conj (PipelineLoadWindow.origin _ _ _ _ L E N0 F I K S0 Q)
         (conj (PipelinePulseLoad.payload _ _ _ _ L E N0 F I K S0 Q (H A)) Mem)))).
     exact (conj S0 Bank).
Qed.
End Step.
End PipelineWalkStep.
