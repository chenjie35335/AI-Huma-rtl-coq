From Huma Require Import HumaDutCsrPathIqLoadResult HumaDutNpcDeepLdIqLsuClean HumaDutNpcDeepLdIqLsuBack.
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
From Huma Require Import HumaDutPipelineLoadOperand HumaDutPipelineLoadPaCertain
 HumaDutPipelineLoadAgReady HumaDutNpcDeepLdIqLsuFault.
From Huma Require Import HumaDutPipelineLoadBusyLaunch HumaDutNpcDeepStaTlbBusyEffective
 HumaDutPipelineStoreBoth HumaDutPipelineLoadAgDecode HumaDutCsrPathIqRs1 HumaDutPc.
From Huma Require Import HumaDutPipelineLoadReturned HumaDutPipelineLoadPf HumaDutPipelineDelivery
 HumaDutPipelineStoreWindow HumaDutStqStaMode HumaDutNpcDeepStaTlbStable.
From Huma Require Import HumaDutPipelineLoadWrite HumaDutCsrEvent.
From Huma Require Import HumaDutPipelineLoadWindow HumaDutPipelineLoadPfFinal.
From Huma Require Import HumaDutPipelineLoadRetired HumaDutPipelineLoadWord HumaDutExLoadAgFinal
 HumaDutExLoadAgUpdate HumaDutPipelineLoadPaVa HumaDutExLoadReplay.
From Huma Require Import HumaDutPipelineLoadMatch HumaDutPipelineLoadReply HumaDutPipelineLoadConsensus.
From Huma Require Import HumaDutPipelineLoadBus HumaDutPipelineLoadReplay HumaDutPipelineLoadIssued
 HumaDutNpcDeepLdKeep HumaDutNpcDeepLdWindow HumaDutNpcDeepLdIssue HumaDutNpcDeepLdDistinct
 HumaDutNpcDeepTagUnited HumaDutFrontRetired HumaDutCsrPathIqLoadPending HumaDutPipelineLoadEqual
 HumaDutPipelineLoadSaved HumaDutPipelineLoadDevicePort HumaDutPipelineLoadDevice HumaDutPipelineLoadForward
 HumaDutPipelineLoadWordMux HumaDutPipelineLoadRealign HumaDutPipelineLoadExtract HumaDutExLoadTree HumaDutExLoadMux HumaDutPc
 HumaDutNpcDeepLdIqLsuResult HumaDutNpcDeepLdIqLsuMux.
From Huma Require Import HumaDutPipelineLoadFormat HumaDutPipelineLoadWordPins HumaDutReadZero.
From Huma Require Import HumaDutPipelineLoadHazard HumaDutPipelineStoreResidency
 HumaDutPipelineLoadPhysicalData HumaDutPipelineStoreReport HumaDutStqProtocol.
From Huma Require Import HumaDutPipelineStoreChecker HumaDutPipelineSv32Load HumaDutPipelineFetchReport
 HumaDutPipelineWalk HumaDutPipelineDirect HumaDutPtwNextLineRecords HumaDutFaultData
 HumaDutKnownMismatch HumaDutCsrPathExact HumaDutPipelineLoadGuarded HumaDutPipelineLoadWordMux.
From Huma Require Import HumaDutPipelineMemoryChecker HumaDutPipelineEpochScan.
From Huma Require Import HumaDutPipelinePulseCheck HumaDutPipelinePulseRetire HumaDutPipelineWakeFind
 HumaDutPipelineEpochService HumaDutPipelineLoadEqual HumaDutStqFastTypeQBPayload
 HumaDutStqFastTypeQBPayloadAge HumaDutPipelineStoreBoth HumaDutPipelineLoadWindow.
From Huma Require Import HumaDutPipelineLoadWrite.
From Huma Require Import HumaDutPipelinePulseEvidence HumaDutPipelineLoadPfFinal
 HumaDutWbRobNonzero.
From Huma Require Import HumaDutPipelinePulseFinal.
From Huma Require Import HumaDutPipelinePulseLoad HumaDutPrf HumaDutWbRobCommit HumaDutPipelineLoadHeld HumaDutStateNextProducer HumaDutNpcDeepLdIqLsuStable HumaDutArbReplay HumaDutArbResults HumaDutStqFastHistory.
From Huma Require Import HumaDutPipelineLoadNormal.
From Huma Require Import HumaDutPipelineTranslated HumaDutPipelineRetirement HumaDutPipelineConsumer HumaDutPipelineSv32Load HumaDutStqFastTypeStore.
From Huma Require Import HumaDutPipelineLoadNormalSingle HumaDutPipelinePeripheral.
From Huma Require Import HumaDutPipelineLoadBoundary HumaDutPipelineLoadFlushReply
 HumaDutPipelineLoadFlushData HumaDutPipelineLoadFieldMapped HumaDutCsrIrq HumaDutLdEnable.
From Huma Require Import HumaDutPipelineLoadOffsetHit HumaDutPipelineLoadField HumaDutPipelineLoadMatch
 HumaDutPipelineLoadNormalCache HumaDutPipelineLoadPaHistory HumaDutPipelineLoadPaStep
 HumaDutPipelineLoadOffsetData HumaDutPipelineStorePhysical HumaDutPipelineLoadFieldReference
 HumaDutPipelineLoadEffective HumaDutExLoadAgFinal HumaDutExLoadAgHistory HumaDutLdOwnerHistory
 HumaDutExLoadFields HumaDutExLoadResolve HumaDutPipelineLoadExact HumaDutPipelineLoadFlushValue
 HumaDutPipelineLoadNormal HumaDutLdOwnerRead HumaDutExLoadAgUpdate HumaDutPipelineLoadPaSelect
 HumaDutPipelineLoadDevice HumaDutPipelineLoadRealign HumaDutPipelineLoadExtract HumaDutPipelineLoadReply
 HumaDutPipelineLoadWordBank HumaDutLoadAddress HumaDutEdge HumaDutBus.
From Huma Require Import HumaDutPipelineLoadDeliveryExact HumaDutPipelineFiltered.
From Huma Require Import HumaDutPipelineDeviceOffsets.
From Huma Require Import HumaDutPipelineAccess HumaDutPipelineDataEffective HumaDutPipelineWalkRequest
 HumaDutPipelineIrqAdmits HumaDutIrqExact.
From Huma Require Import HumaDutPipelineLoadPaActual HumaDutPipelineLoadField.
From Huma Require Import HumaDutPipelineLoadNormal.
From Huma Require Import HumaDutPipelineLoadSelect HumaDutPipelineLoadDirect
 HumaDutPipelineLoadNoTake HumaDutPipelineLoadNoTakeCache HumaDutNpcDeepLdIqLsuPriority.
From Huma Require Import HumaDutPipelineLoadBits.
From Huma Require Import HumaDutPipelineLoadNormalPort HumaDutPipelineLoadMatch.
From Huma Require Import HumaDutPipelineLoadPaSource HumaDutPipelineL1Unique
 HumaDutPipelineLoadPaWire HumaDutPipelineAgState HumaDutPipelineRpUnique
 HumaDutNpcDeepLdIqRpResident HumaDutNpcDeepLdIqRpLive HumaDutNpcDeepLdKeep.
From Huma Require Import HumaDutPipelineLoadLaunchSet HumaDutNpcDeepLdIqLsuHasData HumaDutExLoadQueue.
From Huma Require Import HumaDutPipelineEpochWinner HumaDutPipelineWriteRows HumaDutPipelineWriteDcl.
From Huma Require Import HumaDutPipelineLoadFlushIssued HumaDutNpcDeepLdWindow
 HumaDutPipelineLoadPending HumaDutPipelineLoadUnique HumaDutPipelineLoadEqual.
From Huma Require Import HumaDutPipelineLoadRawPins HumaDutPipelineWriteLaunch HumaDutPipelineWriteDuplicate.
From Huma Require Import HumaDutPipelineLoadTake HumaDutPipelineLoadShifted
 HumaDutPipelineLoadExpand HumaDutPipelineLoadExpandPins HumaDutCapture HumaDutExLoadMux
 HumaDutExLoadResponse HumaDutPc HumaDutPipelineLoadExtend HumaDutLoadCore HumaDutPipelineLoadWbd
 HumaDutPipelineLoadRawBypass HumaDutPipelineLoadFallback HumaDutNpcBankCheck HumaDutPipelineLoadErase.
From Huma Require Import HumaDutResultCheck HumaDutStore HumaDutPipelineLoadWordBank HumaNative.
From Huma Require Import HumaDutPipelineLoadSample HumaDutPipelineLoadNoTake.
Import Bus ReadZero LoadLogic NpcBankCheck.

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutArbBus HumaDutExLoadResponse.
From Huma Require Import HumaDutExLoadAgSelect HumaDutStq.
From Huma Require Import HumaDutNpcDeepLdIqLsuValid.
From Huma Require Import HumaDutNpcDeepLdIqLsuStage.
From Huma Require Import HumaDutNpcDeepLdIqLsuPairs.

From Huma Require Import HumaDutPipelineWritePriority HumaDutPipelineWriteEvidence HumaDutPipelineWriteMixed HumaDutPipelineWriteLaunch.

From Huma Require Import HumaDutPipelineLoadGroup HumaDutPipelineWriteWinner
 HumaDutPipelineOverlap HumaDutPipelineWriteRows HumaDutPipelineWriteMux
 HumaDutPipelineWriteIndex HumaDutNpcDeepLdIqLsuHasData HumaDutExMulCapture
 HumaDutPipelineLoadRawBypass HumaDutPipelineLoadFallback HumaDutPipelineLoadSample
 HumaDutNpcBankCheck HumaDutNpcDeepLdEval HumaDutResultCheck HumaDutExLoadMux.
From Huma Require Import HumaDutPipelineLoadWbd.
From Huma Require Import HumaDutPipelineLoadFwdPlace HumaDutPipelineLoadFwdMux.
From Huma Require Import HumaDutPipelineLoadFwdState HumaDutPipelineLoadFwdWinner HumaDutPipelineLoadNoTakeCache
 HumaDutPipelineLoadNoTakeWake HumaDutPipelineWriteDc HumaDutNpcDeepLdArrival HumaDutNpcDeepLdIqLsuSpan
 HumaDutNpcDeepLdArmed HumaDutLdOwnerHistory HumaDutReadRoute.
From Huma Require Import HumaDutPipelineLoadFwdRaw HumaDutPipelineLoadAgSum HumaDutPipelineL1Bus
 HumaDutPipelineL1Slots HumaDutPipelineL1Rank HumaDutPipelineLoadPaSource HumaDutPipelineLoadPaReplay
 HumaDutPipelineLoadPaForward HumaDutExLoadArray HumaDutExLoadMeta HumaDutExLoadPort HumaDutPipelineL1Unique
 HumaDutNpcDeepLdIqLsuTlMux HumaDutRobFlags.
From Huma Require Import HumaDutPipelineLoadFwdCode HumaDutPipelineLoadFwdStatus HumaDutPipelineLoadFinalSample.
Module PipelineLoadFwdFinal.
Import WbRobRetained PipelineLoadFinalSample.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis Tr:LdEnable.trap old=false.
Hypothesis Arb:CsrIrq.arbitration old st.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.
Hypothesis Addr:PipelineLoadField.address env s j.
Let va:=PipelineLoadEffective.address env s j.
Let op:=LoadHistory.key x.
Let n:=ExLoadRetire.robno old i.
Theorem single p b (Fin:ExLoadLast.final s j n (S p) b) (NZ:bitSlice x 7 12<>0):
 let d:=fst(s p) in let e:=fst(s(S p)) in let q:=ExLoadAgIssue.slot e b in
 NpcDeepLdKeep.state e q=9 -> forall r,PipelineLoadLaunchSet.lanes d q=[r] ->
 let l:=PipelineWriteDuplicate.index_of r in PipelineLoadDirect.chosen d l=true ->
 ports env s j (S p) q=[PipelineLoadExtract.extract op (PipelineLoadExtract.lane (PipelineLoadPhysicalData.raw e q) va)].
 intros d e q V r A l Y.
 apply (PipelineLoadFwdStatus.single _ _ _ _ L E N0 Tr Arb K Addr _ _ Fin NZ V r A Y). left.
 pose proof (prefix _ _ _ _ (S p) L ltac:(destruct Fin;lia)) as M.
 pose proof (PipelineLoadLaunchSet.exact_lanes _ _ _ _ _ M
    (PipelineLoadNormalPort.lane _ _ _ _ _ _ M (proj1 (proj2 Fin)) V)) as X.
 fold d e q in X. rewrite A in X.
 assert (U:In r (NpcDeepLdIqLsuPriority.inputs e q)) by (rewrite X;now left).
 apply filter_In in U as [J T].
 destruct (PipelineWriteDuplicate.layout _ J) as [I [B C]].
 unfold NpcDeepLdIqLsuPriority.matches in T. rewrite B,C,andb_true_iff,Z.eqb_eq in T.
 destruct (PipelineWriteLaunch.launch _ _ _ _ _ _ M I (proj1 T) (proj2 T)) as [W|[Z _]].
 2:{ change (PipelineLoadDirect.chosen d l=false) in Z. congruence. }
 assert (Np:StqFastTypeQNoA.rv32im s (S p)) by (intros v m G;apply N;destruct Fin;lia).
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ M (proj1 (proj2 Fin)))) as Q.
 destruct (PipelineLoadField.source _ _ _ _ L E N Tr K _ _ Fin) as (k&c&u&a&G&_&AG&Fld).
 destruct (PipelineLoadMatch.unique _ _ _ _ _ _ _ Fin G) as [<- <-].
 assert (Stored:ExLoadAgUpdate.stored (fst(s(S p))) q=LoadHistory.funct3 op mod 8).
 { unfold q,e. rewrite (ExLoadAgHistory.propagated _ _ _ _ _ _ _ M Q AG).
   rewrite (proj2 (ExLoadAgFinal.same_owner _ _ _ _ _ _ _ _ M (proj1 (proj2 Fin)) AG)) in Fld.
   unfold op,x,i. rewrite <- Fld. reflexivity. }
 destruct AG as [Alloc [Time [Age [Got _]]]]. apply LdOwnerHistory.most_recent in Alloc as (_&_&D).
 destruct p as [|h];[lia|].
 destruct (PipelineLoadFlushIssued.available _ _ _ _ L E N0 Tr K (S(S h)) b Fin NZ) as [_ [Sent _]].
 pose proof (PipelineLoadPending.prior _ _ _ _ M h q ltac:(lia) Q Sent V) as Pos.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ M Np) as NA.
 pose proof (PipelineLoadPending.exclusive _ _ _ _ M NA h q ltac:(lia)) as One.
 pose proof (DutEdge.previous _ _ _ _ M) as P.
 assert (No:ExLoadAgUpdate.accepted d q=false).
 { destruct (ExLoadAgUpdate.accepted d q) eqn:Z;[|reflexivity].
   destruct (Frame.at_edge _ _ _ _ P) as [g H].
   pose proof (PipelineLoadFwdRaw.state_of g d q l H Q W) as S0.
   pose proof (NpcDeepLdArrival.prior _ _ _ _ _ P Q ltac:(lia) Z) as F.
   pose proof (NpcDeepLdArrival.launch _ _ _ _ M (proj1 (NpcDeepLdIqLsuSpan.launches _ _ _ _ M NA)) (S h) ltac:(lia) _ Q F) as R.
   pose proof (NpcDeepLdArmed.armed _ _ _ _ _ P Q R) as S1. fold d e q in S1. lia. }
 assert (Age0:(a<S h)%nat).
 { destruct (Nat.eq_dec a (S h));[subst a|lia]. fold d e q in Got. congruence. }
 pose proof (PipelineLoadFwdCode.field _ _ _ _ q l P Q One I (D h ltac:(lia)) W) as Eq.
 fold d in Eq. change (PipelineLoadDirect.fn d l=LoadHistory.funct3 op). rewrite Eq.
 rewrite (PipelineLoadNormalCache.decoded op K) in Stored.
 unfold ExLoadAgUpdate.stored in Stored. rewrite (ExLoadAgUpdate.on_trace _ _ _ _ q M Q) in Stored. pose proof (D (S h) ltac:(lia)) as Reset. fold e q in Reset. rewrite Reset in Stored.
 fold d in Stored. rewrite No in Stored. unfold ExLoadAgUpdate.stored in Stored. now rewrite Zmod_mod in Stored.
Qed.
End Report.
End PipelineLoadFwdFinal.
