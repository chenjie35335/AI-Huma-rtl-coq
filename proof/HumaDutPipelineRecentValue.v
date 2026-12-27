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
From Huma Require Import HumaDutPipelineRetirement HumaDutPipelineDualWitness
 HumaDutPipelineWakeFind HumaDutPipelineRegisterReference HumaDutPipelinePulseCheck
 HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge HumaDutWbRobNonzero
 HumaDutGprIqLayout HumaDutGprIqGrant HumaDutNpcDeepIqHistory HumaDutNpcDeepRecord
 HumaDutRobDonePhysical HumaDutAddMove HumaDutStqDataVersion HumaDutLdOwnerRead
 HumaDutPipelineStoreFault HumaDutPipelineSv32Store HumaDutPipelinePulseRetire.
From Huma Require Import HumaDutNpcDeepLdAg HumaDutNpcDeepLdKeep.
From Huma Require Import HumaDutPipelineBruBusyWitness HumaDutPipelinePulseLoad.
From Huma Require Import HumaDutPipelineRetirement HumaDutPipelineConsumer HumaDutPipelineLoadTwin HumaDutStateNextLocal HumaDutNpcDeepLifeWait
 HumaDutNpcDeepLdIqVersion HumaDutPipelineLoadAgLatch HumaDutExLoadAgIssue
 HumaDutPipelineImpact HumaDutPipelineFiltered HumaDutPipelineLoadEqual HumaDutPipelinePulseCheck.
From Huma Require Import HumaDutPipelineIntegerWbCross.
From Huma Require Import HumaDutPipelinePulseOrigin.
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
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineLoadReport HumaDutStqFastTypeStore HumaDutIrqWinner.

From Huma Require Import HumaDutPipelineLoadPayload.
From Huma Require Import HumaDutStqDataVersion HumaDutAddMove.
From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadAgIssue HumaDutExLoadLast
 HumaDutExLoadRetire HumaDutPipelineLoadEffective HumaDutPipelineLoadPaHistory HumaDutWbRobRetained.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdOwnerRead.

From Huma Require Import HumaDutPipelineLoadPaRoute HumaDutPipelineLoadAgOwner
 HumaDutPipelineLoadAgSent HumaDutPipelineLoadAgLatch HumaDutPipelineLoadAgStay HumaDutCsrPathFlow
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutGprOriginLink HumaDutGprLastOp
 HumaDutStqFastTypeRetire HumaDutWbRobNonzero HumaDutGprPositive HumaDutWbRobOrdinary
 HumaDutOrdinaryEntry HumaDutStqWrite.
From Huma Require Import HumaDutPipelineLoadPrfMux HumaDutPipelineLoadRsIndex
 HumaDutPipelineOperandGrant HumaDutPipelineRegisterVersion HumaDutPipelineLoadAgRoute
 HumaDutPipelineLoadChecker HumaDutFrontTranslation HumaDutPipelineLoadChosen HumaDutChecker.
From Huma Require Import HumaDutPipelineLoadEnSent.
From Huma Require Import HumaDutPipelineLoadBusyLaunch HumaDutNpcDeepStaTlbBusyEffective
 HumaDutPipelineStoreBoth HumaDutPipelineLoadAgDecode HumaDutCsrPathIqRs1 HumaDutPc.
From Huma Require Import HumaDutPipelineLoadOperand HumaDutPipelinePulseFinal HumaDutPipelinePulseCheck HumaDutPipelinePulseRetire HumaDutPipelineLoadPfFinal HumaDutLdEnable HumaDutExLoadAgFinal HumaDutPipelineLoadPaAccept.
From Huma Require Import HumaDutPipelinePulseEvidence HumaDutNpcDeepLdIqNetworks.
From Huma Require Import HumaDutPipelineLoadPaActual HumaDutPipelineLoadFieldOperand
 HumaDutPipelineLoadPaVa HumaDutPipelineLoadFieldMapped HumaDutPipelineLoadField
 HumaDutCsrIrq HumaDutPtwNextRefFault HumaDutWalkNext HumaDutStqStaMode HumaDutNpcNextIndirect.

From Huma Require Import HumaDutPipelineIntegerCross HumaDutPipelineIntegerReplay HumaDutPipelineLoadBase
 HumaDutPipelineRegisterReference HumaDutPipelineWakeFind HumaDutLdOwnerRead HumaDutNpcDeepLdIqHistory.
From Huma Require Import HumaDutPipelineMemoryRisk HumaDutPipelineConsumerTwin HumaDutPipelineWakeEarly
 HumaDutStqFastTypeQBPaidResident HumaDutPipelineIntegerReplay HumaDutPipelineIntegerWbCross
 HumaDutStqFastHistory HumaDutWbRobCommit HumaDutArbResults HumaDutNpcDeepLdKeep HumaDutNpcDeepLdWindow
 HumaDutNpcDeepLdFree HumaDutNpcDeepLdIqLsuSticky HumaDutNpcDeepLdIqLsuSpan HumaDutWbRobRetained
 HumaDutWbRobEdge HumaDutStqDataVersion HumaDutCsrPathIqOperandMap HumaDutNpcDeepLdIqVersion.
From Huma Require Import HumaDutLdOwnerRead HumaDutExLoadAgUpdate HumaDutArbReplay.
From Huma Require Import HumaDutPipelineRecentPair.
Module PipelineRecentValue.
Import PipelineMemoryRisk PipelineRegisterReference PipelineWakeFind WbRobRetained.
(* A crossed write must be the penultimate physical result, independently
   of which of the consumer issue networks actually sampled the value. *)
Definition alternate s (v:nat*Z) :=
 let normal:=StqDataVersion.fetch s v in
 if PipelineRecentPair.pair s v then
 match latest s (snd v) (fst v) with
 | Some u=>match latest s (snd v) u with
   | Some p=>PipelineIntegerReplay.merged s p (snd v)
   | None=>normal end
 | None=>normal end
 else normal.
Lemma sampled s (v:nat*Z) p k d:
 (p<k)%nat -> StqFastHistory.active s p (fst v) ->
 PipelineIntegerWbCross.changed s p k (fst v) d (snd v) -> PipelineRecentPair.pair s v=true ->
 NpcDeepLdIqNetworks.read (fst(s k)) (snd v)=alternate s v.
Proof.
 intros Time A C Pair.
 destruct C as [(u&q&U&Q&Un&Held&W&W'&D&S0&D'&S1&Mid&Rest&Read&Af&Diff) [_ (t0&q0&_&_&(_&_&_&tail&_&Or&_)&_&_&Ne)]].
 assert (Early:ArbResults.results (fst(s p)) (snd v)<>[]).
 { intro M. assert (Zero:PipelineIntegerReplay.merged s p (snd v)=0) by (unfold PipelineIntegerReplay.merged;now rewrite M).
   rewrite Zero in Or,Ne. symmetry in Or. apply Z.lor_eq_0_iff in Or. exact (Ne (eq_sym (proj1 Or))). }
 assert (Late:ArbResults.results (fst(s u)) (snd v)<>[]).
 { intro M. apply Diff. rewrite <-Af. symmetry.
   destruct (ArbResults.results (fst(s p)) (snd v)) as [|y ys] eqn:E0;[contradiction|].
   apply (PipelineIntegerReplay.first s p (fst v) (snd v) y ltac:(lia) A).
   - rewrite E0;now left.
   - intros t1 T1. destruct (Nat.lt_trichotomy t1 u) as [Z0|[->|Z0]];[apply Mid;lia|exact M|apply Rest;lia]. }
 unfold alternate. rewrite Pair,(PipelineMemoryRisk.last s _ _ u (proj2 U) Late Rest),
   (PipelineMemoryRisk.last s _ u p ltac:(lia) Early Mid). exact Read.
Qed.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let ver b:=version old j i x b.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s (S j).
Lemma value t d h z k b:PipelineConsumer.source env s j t (snd (ver b)) k ->
 (S k<j /\ h<k /\ z<18 /\ 17<=stamp h z)%nat ->
 pulse s t (snd (ver b)) h d z ->
 PipelineIntegerWbCross.changed s (stamp h z) k (fst (ver b)) d (snd (ver b)) ->
 NpcDeepLdIqNetworks.read (fst(s k)) (snd (ver b))=alternate s (ver b).
Proof.
 intros R J Y C.
 exact (sampled s (ver b) (stamp h z) k d ltac:(unfold stamp;destruct (z<?4)%nat;lia)
   (PipelineRecentPair.active _ _ _ _ L E N t d h z k b R ltac:(lia) Y) C
   (PipelineRecentPair.needed _ _ _ _ L E N t d h z k b R J Y C)).
Qed.
End Trace.
End PipelineRecentValue.
