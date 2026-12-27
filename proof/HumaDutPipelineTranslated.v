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
Module PipelineTranslated.
Import PipelineClosure PipelineRetirement Bus Frame.
Section Step.
Variables (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Definition decode:=
 GprPositiveLookup.encoding x \/ PipelineBranch.supported x \/
 (StqProtocol.stores (LoadHistory.key x)=true /\ PipelineSv32Store.permit old i=true) \/
 (LoadHistory.loads (LoadHistory.key x)=true /\ PipelineSv32Load.permit old i=true).
Definition controls:=ordinary s j /\ PipelineWalk.request env s j i x /\ decode /\ ~mismatch env s j.
Definition operation:=
 GprPositiveLookup.encoding x \/ PipelineBranch.supported x \/
 (StqProtocol.stores (LoadHistory.key x)=true /\ PipelineSv32Store.permit old i=true) \/
 (LoadHistory.loads (LoadHistory.key x)=true /\ PipelineSv32Load.permit old i=true /\
   (FaultData.aligned st -> PipelineMemoryChecker.supplied env s j)).
Definition context:=ordinary s j /\ PipelineWalk.request env s j i x /\ operation /\ ~mismatch env s j.
Lemma weaken:context -> controls.
Proof. unfold context,controls,decode,operation. tauto. Qed.
Variables (init:State).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis W:PipelineWalk.request env s j i x.
Lemma fault:FetchValid.fault old i=false.
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as B. fold i in B.
 pose proof (StqFastTypeRetire.clean _ _ _ _ _ L B E (proj1 (OrdinaryEntry.quiet _ _ _ _ L E F I))) as C.
 unfold RobFlags.exceptions in C. rewrite !orb_false_iff in C.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (proj1 (MatchDiagVa.fault_iff d old H i B)
   (PipelineFtqFault.ports _ _ _ _ P N i B 3%nat ltac:(lia))
   (proj2 (MatchDiagJoint.enable _ _ _ _ i P) (proj2 E))) as X.
 rewrite (proj1 (proj2 (proj2 (WalkFtq.taps old i B)))). change ((MatchDiagVa.fault_bit old i=?1)=false). rewrite X.
 exact (proj1 (proj1 (proj1 (proj1 C)))).
Qed.
Lemma translated:FrontTranslation.memory env s j.
Proof. exact (PipelineWalk.memory _ _ _ _ L E N W). Qed.
Lemma fetched:NpcFetch.fetched st=true.
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ P N)) as R.
 pose proof (FaultPage.accepted _ _ _ _ L E (proj2 (FrontTranslation.reduce _ _ _ _ L
   (or_intror (conj (or_intror R) translated))))) as X. fold st old i in X. rewrite fault in X. exact X.
Qed.
Lemma accepts:PipelineFetchReport.accepts old i=true.
Proof. exact (eq_trans (eq_sym (PipelineFetchReport.selected _ _ _ _ L)) fetched). Qed.
Hypothesis O:decode.
Hypothesis G:~mismatch env s j.
Lemma no_irq:CsrIrq.taken old=false.
Proof.
 pose proof (proj1 (OrdinaryEntry.quiet _ _ _ _ L E F I)) as T.
 exact (proj1 (proj1 (orb_false_iff _ _) T)).
Qed.
Lemma exclusions: ~KnownMismatch.seip env s j i /\
 (PipelineBranch.supported x -> word st 215646=0) /\
 ((StqProtocol.stores (LoadHistory.key x)=true \/ LoadHistory.loads (LoadHistory.key x)=true) ->
 FaultData.aligned st).
Proof.
 pose proof G as D. unfold mismatch in D. fold old st i x in D. rewrite no_irq in D.
 split;[intro X;apply D;left;exact (proj1 (pin env s j init L E) X)|]. split.
 - intro. destruct (Z.eq_dec (word st 215646) 0);tauto.
 - intro. apply PipelineStable.aligned. tauto.
Qed.
Theorem fixed n:(n<71)%nat -> ~PipelineStable.affected env s j n -> PhysicalEvent.passes st n.
Proof.
 intros R A. unfold PipelineStable.affected in A. fold old i x in A.
 destruct exclusions as [Z [B Y]].
 destruct O as [K|[K|[[K D]|[K D]]]].
 - pose proof (PipelineFetchReport.integer_clear _ _ _ _ L E N F I K accepts) as C.
   apply (PipelineStable.common_memory env s j init L E N0 n (Arithmetic.common _ _ _ _ L E
    (PipelineArithmetic.normal_clear _ _ _ _ L N E (conj C K))) translated Z R).
   intro T. apply (PipelineIntegerReport.controls _ _ _ _ L N E C K n).
   assert (~(69<=n)%nat) by tauto. lia.
 - destruct (PipelineTranslatedBranch.facts _ _ _ _ L E N0 F I K fetched (B K)) as [C J].
   apply (PipelineStable.common_memory env s j init L E N0 n C translated Z R).
   intro T. apply J. assert (n<>24%nat) by tauto. lia.
 - pose proof (Y (or_introl K)) as Al.
   apply (PipelineStable.common_memory env s j init L E N0 n
     (PipelineStoreChecker.common _ _ _ _ L E N0 F I K (conj accepts (conj Al D))) translated Z R).
   intro T. apply (PipelineSv32Store.priority _ _ _ _ L E N F I K n accepts Al D T).
   + intro X. exfalso. tauto.
   + intro X. left. fold i x. destruct (Z.eq_dec (bitSlice x 20 25) 0);tauto.
 - assert (S0:PipelineLoadReport.safe env s j) by exact (conj accepts (conj (Y (or_intror K)) D)).
   assert (n<>19%nat /\ n<>20%nat) by tauto.
   destruct (Z.eq_dec (bitSlice x 7 12) 0) as [J|J].
   + exact (PipelineTranslatedLoad.zero _ _ _ _ L E N0 F I K W S0 Z J n ltac:(lia)).
   + assert (~(69<=n)%nat) by tauto.
     exact (PipelineTranslatedLoad.common _ _ _ _ L E N0 F I K W S0 Z n ltac:(lia)).
Qed.
Lemma masks:PipelineStable.store_signals env s (S j).
Proof.
 intros r J. injection J as ->. intros a b h _ _ K.
 split;[exact (PipelineStoreMasks.enable _ _ _ _ L E N F I K)|].
 apply (PipelineStoreStrobe.masks _ _ _ _ L E N F I K).
 apply (proj2 (PipelineSv32Store.store25 _ _ _ _ L E N F I K)).
 split;[exact accepts|]. split;[exact (proj2 (proj2 exclusions) (or_introl K))|].
 change (StqProtocol.stores (LoadHistory.key x)=true) in K.
 pose proof (StqFastTypeStore.store_opcode _ K) as X.
 destruct O as [B|[B|[[_ D]|[Q _]]]].
 - destruct B as [Y|[Y|[[Y _]|[Y _]]]];congruence.
 - destruct (proj1 B) as [Y|[Y|Y]];congruence.
 - exact D.
 - pose proof (StqFastTypeStore.load_opcode _ Q). congruence.
Qed.
End Step.
End PipelineTranslated.
