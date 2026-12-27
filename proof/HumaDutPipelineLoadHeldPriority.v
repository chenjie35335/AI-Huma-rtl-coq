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
From Huma Require Import HumaDutPipelineLoadNoTakePort HumaDutPipelineLoadNoTakeWake
 HumaDutPipelineLoadDeviceSeen HumaDutPipelineLoadChannel HumaDutPipelineLoadEntry HumaDutPipelineLoadEntryPf
 HumaDutNpcDeepLdIqLsuDataGate HumaDutNpcDeepLdIqLsuResult HumaDutNpcDeepLdIqLsuCapture
 HumaDutNpcDeepLdIqLsuBank HumaDutNpcDeepLdIqLsuWbp HumaDutNpcDeepLdIqLsuFault
 HumaDutNpcDeepLdGate HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval HumaDutNpcDeepLdAg
 HumaDutNpcDeepLdState HumaDutPipelineLoadGroup HumaDutNpcDeepLdFlush.
From Huma Require Import HumaDutPipelineLoadHeldStep HumaDutExLoadAgPins HumaDutStq HumaDutLdOwnerUpdate
 HumaDutNpcDeepLdResponse HumaDutPipelineLoadAgReady HumaDutPipelineLoadDeviceSeen HumaDutNpcDeepLdFree.
From Huma Require Import HumaDutPipelineLoadHeldWindow HumaDutNpcDeepLdIqLsuDataPins HumaDutPipelineWriteParkPins
 HumaDutPipelineLoadFwdMux HumaDutRobFlags HumaDutReadRoute.
From Huma Require Import HumaDutPipelineLoadHeldCapture HumaDutPipelineLoadHeldDecode
 HumaDutNpcDeepLdArrival HumaDutNpcDeepLdArmed HumaDutNpcDeepLdIqLsuSpan.
From Huma Require Import HumaDutPipelineLoadHeldMeta HumaDutNpcDeepLdEligible HumaDutPipelineWriteDc.
From Huma Require Import HumaDutPipelineLoadHeldMux.
From Huma Require Import HumaDutPipelineLoadHeldReport HumaDutPipelineLoadHeldIdle.
From Huma Require Import HumaDutPipelineLoadHeldExact HumaDutPipelineLoadWakeSet HumaDutPipelineLoadWakeSetPins
 HumaDutPipelineLoadWakeCapture HumaDutPipelineLoadWakeCtrl HumaDutPipelineLoadWakeGo HumaDutPipelineLoadWakePins
 HumaDutPipelineLoadWakePmux HumaDutPipelineLoadWakePack HumaDutPipelineLoadWakeIdle HumaDutReclaim.
From Huma Require Import HumaDutPipelineLoadHeldWakePins HumaDutPipelineLoadHeldRetry.
From Huma Require Import HumaDutPipelineLoadHeldWakeBus.
From Huma Require Import HumaDutPipelineLoadHeldClear HumaDutPipelineLoadHeldBlock
 HumaDutPipelineLoadHeldWakeFinal HumaDutPipelineLoadHeldWakeRead HumaDutPipelineLoadHeldEarlyFinal
 HumaDutNpcDeepLdIqLsuPriority HumaDutNpcDeepLdIqLsuPick HumaDutNpcDeepLdWrite HumaDutExLoadQueue
 HumaDutNpcDeepLdMask HumaDutNpcDeepLdIqLsuDataGate.
From Huma Require Import HumaDutPipelineLoadNoTakeState.
From Huma Require Import HumaDutPipelineLoadHeldKind HumaDutPipelineLoadHeldMm.
From Huma Require Import HumaDutPipelineLoadHeldEntry HumaDutNpcDeepLdIqLsuTlCheck
 HumaDutPipelineLoadFwdStatus HumaDutPipelineLoadFwdRaw HumaDutPipelineLoadFwdCode HumaDutPipelineLoadFwdPlace
 HumaDutPipelineLoadUnique HumaDutPipelineLoadPending HumaDutNpcDeepLdIqLsuHasData HumaDutPipelineWriteDuplicate
 HumaDutPipelineWriteLaunch HumaDutPipelineLoadDirect HumaDutPipelineLoadNormalPort HumaDutPipelineLoadSelect
 HumaDutPipelineLoadOffsetData HumaDutPipelineWriteIndex HumaDutPipelineLoadRawPins HumaDutPipelineLoadHeldEarlyCode
 HumaDutNpcDeepLdIqLsuDirect HumaDutPipelineLoadBits.
Module PipelineLoadHeldPriority.
Import NpcDeepLdKeep PipelineLoadHeldEntry.
Definition head e q l:=exists r tail,NpcDeepLdIqLsuPriority.inputs e q=r::tail /\
 l=PipelineWriteDuplicate.index_of r.
Lemma launch init env s p q l:DutTrace.legal init env s (S p) ->
 let d:=fst(s p) in let e:=fst(s(S p)) in head e q l ->
 (14<=l<18)%nat /\ NpcDeepLdIqLsuMux.result e q=PipelineLoadEqual.payload e (PipelineLoadDirect.lane l) /\
 (PipelineWriteLaunch.wbd d q l \/ PipelineWriteLaunch.dcl d q l).
Proof.
 intros M d e (r&tail&List&->).
 assert (InR:In r (NpcDeepLdIqLsuPriority.inputs e q)) by (rewrite List;now left).
 apply filter_In in InR as [J X].
 destruct (PipelineWriteDuplicate.layout _ J) as [I [B C]].
 unfold NpcDeepLdIqLsuPriority.matches in X. rewrite B,C,andb_true_iff,Z.eqb_eq in X.
 split;[exact I|]. split.
 - rewrite (PipelineLoadNormalPort.identity _ J).
   exact (PipelineLoadEqual.head e q NpcDeepLdIqLsuDirect.portset _ _ List).
 - exact (PipelineWriteLaunch.launch _ _ _ _ _ _ M I (proj1 X) (proj2 X)).
Qed.
Lemma good init env s h q l:DutTrace.legal init env s (S(S h)) -> StqFastTypeQNoA.rv32im s (S(S h)) ->
 let d:=fst(s(S h)) in let e:=fst(s(S(S h))) in
 0<=q<64 -> NpcDeepLdAg.sent e q=true -> state e q=9 -> NpcDeepLdIqLsuFault.failed e q=false ->
 head e q l -> PipelineWriteLaunch.wbd d q l ->
 word d (NpcDeepLdIqLsuHasData.status l)<>2.
Proof.
 intros M N d e Q Sent V F (r&tail&List&->) [Y _].
 pose proof (StqFastTypeQNoA.plain _ _ _ _ M N) as NA.
 pose proof (PipelineLoadPending.prior _ _ _ _ M h _ ltac:(lia) Q Sent V) as P.
 assert (InR:In r (NpcDeepLdIqLsuPriority.inputs e q)) by (rewrite List;now left).
 apply filter_In in InR as [J X].
 destruct (NpcDeepLdIqLsuBack.before _ _ _ _ _ M NA ltac:(lia) Q Sent V F) as [h0 [Eq Z]].
 replace h0 with h in Z by lia.
 pose proof (NpcDeepLdIqLsuTlCheck.clean _ _ _ _ _ _ M Q J X Z
   (PipelineLoadUnique.unique _ _ _ _ _ (DutEdge.previous _ _ _ _ M)
    (PipelineLoadPending.exclusive _ _ _ _ M NA h _ ltac:(lia)))) as T.
 apply andb_true_iff in T as [_ T].
 rewrite (PipelineLoadFwdStatus.ready _ J),(NpcDeepLdIqLsuHasData.sampled _ _ _ _ _ M (proj1 (PipelineWriteDuplicate.layout _ J))) in T.
 fold d in T. intro B. rewrite Y,B in T. discriminate.
Qed.
Lemma bypass init env s h q l code va:DutTrace.legal init env s (S(S h)) -> StqFastTypeQNoA.rv32im s (S(S h)) ->
 let d:=fst(s(S h)) in let e:=fst(s(S(S h))) in
 0<=q<64 -> NpcDeepLdAg.sent e q=true -> state e q=9 -> NpcDeepLdIqLsuFault.failed e q=false ->
 head e q l -> PipelineWriteLaunch.wbd d q l -> LoadHistory.loads code=true ->
 ExLoadAgUpdate.stored e q=LoadHistory.funct3 code -> word e (LdOwnerRead.ff q 21) mod 4=va mod 4 ->
 (forall z,PipelineLoadExtract.extract code (PipelineLoadExtract.lane (PipelineLoadRealign.position z va) va)=
    PipelineLoadExtract.extract code (z mod 2^32)) ->
 NpcDeepLdIqLsuMux.result e q=PipelineLoadExtract.extract code (PipelineLoadExtract.lane (PipelineLoadPhysicalData.raw e q) va).
Proof.
 intros M N d e Q Sent V F Head W K Stored Off Align.
 destruct (launch _ _ _ _ _ _ M Head) as [I [Eq _]].
 pose proof (StqFastTypeQNoA.plain _ _ _ _ M N) as NA.
 pose proof (PipelineLoadPending.prior _ _ _ _ M h _ ltac:(lia) Q Sent V) as Pos.
 pose proof (PipelineLoadPending.exclusive _ _ _ _ M NA h q ltac:(lia)) as One.
 destruct (PipelineLoadFwdRaw.trace _ _ _ _ _ _ M N Q One I V W (good _ _ _ _ _ _ M N Q Sent V F Head W)) as [No Raw].
 pose proof (DutEdge.previous _ _ _ _ M) as P.
 pose proof (NpcDeepLdIqLsuBack.prior _ _ _ _ _ M Q Sent V) as Prev.
 pose proof (NpcDeepLdIqLsuBack.fresh _ _ _ _ _ M NA Q Sent) as A.
 pose proof (NpcDeepLdIqLsuBack.fresh _ _ _ _ _ P ltac:(intros y m J;apply NA;lia) Q Prev) as A0.
 pose proof (PipelineLoadFwdCode.field _ _ _ _ _ _ P Q One I A0 W) as Fn.
 unfold ExLoadAgUpdate.stored in Stored. unfold e in Stored.
 rewrite (ExLoadAgUpdate.on_trace _ _ _ _ _ M Q),A,No in Stored.
 unfold ExLoadAgUpdate.stored in Stored. rewrite Zmod_mod in Stored.
 pose proof (PipelineLoadPaVa.update _ _ _ _ _ M Q A) as Va.
 rewrite No in Va. unfold PipelineLoadPaVa.current in Va.
 pose proof (f_equal (fun z=>z mod 4) Va) as X. cbn beta in X.
 rewrite !PipelineLoadNormalCache.low in X. fold d e in Raw,X,Eq.
 assert (Y:PipelineLoadDirect.chosen d l=true) by exact (proj1 W).
 rewrite Eq,Raw. unfold e at 1. rewrite (PipelineLoadDirect.value _ _ _ _ _ _ M I K).
 - unfold PipelineLoadDirect.shifted. fold d. rewrite Y.
   unfold PipelineLoadRealign.position,PipelineLoadRealign.off. rewrite <-X,Off.
   pose proof (Align (word d (id (PipelineLoadFwdPlace.src l)))) as Z.
   destruct (Frame.at_edge _ _ _ _ P) as [g H].
   destruct (proj1 (PipelineLoadExpand.ports _ I)) as (_&_&R&_).
   unfold PipelineLoadFwdPlace.src in Z.
   rewrite (Z.mod_small _ _ (proj1 (PhysicalPc.get g d H _ _ _ _ R))) in Z.
   symmetry. exact Z.
 - unfold PipelineLoadDirect.field. fold d in Fn,Stored|-*. rewrite Y,Fn. exact Stored.
Qed.
End PipelineLoadHeldPriority.
