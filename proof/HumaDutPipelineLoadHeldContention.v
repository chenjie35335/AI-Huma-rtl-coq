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
From Huma Require Import HumaDutPipelineLoadLaunchSet HumaDutPipelineEpochWinner HumaDutPipelineWriteDcl
 HumaDutPipelineWriteRsMux HumaDutPipelineWriteRsPins HumaDutPipelineWriteL3 HumaDutPipelineLoadHeldPriority
 HumaDutPipelineWriteState.
From Huma Require Import HumaDutPipelineLoadHeldPort.
Module PipelineLoadHeldContention.
Import NpcDeepLdEval NpcDeepLdWires PipelineLoadHeldDecode PipelineLoadHeldMux PipelineLoadHeldIdle NpcDeepLdKeep.
Local Opaque wires NpcDeepLdIqLsuDataPins.port.
Lemma stage d st q:observed d st -> 0<=q<64 -> PipelineLoadWordMux.cached st q=true ->
 flag st (id (wires q 50%nat))=true ->
 word st (id (wires q 26%nat))=6 /\ flag st (id (NpcDeepLdGate.parked (NpcDeepLdGate.route q)))=false.
Proof.
 intros H Q C J0. destruct (andb_prop _ _ C) as [Ok Hit].
 pose proof (keep _ _ _ H Q Ok (proj1 (Z.eqb_eq _ _) Hit)) as No.
 pose proof (NpcDeepLdWires.verified _ Q) as V. unfold NpcDeepLdWires.check in V. set (p:=wires q) in *.
 destruct (andb_prop _ _ V) as [Va Vb]. clear V.
 destruct (andb_prop _ _ Va) as [Vaa Vab]. clear Va.
 destruct (andb_prop _ _ Vaa) as [Vaaa Vaab]. clear Vaa.
 destruct (andb_prop _ _ Vaaa) as [Vaaaa Vaaab]. clear Vaaa.
 destruct (andb_prop _ _ Vaaaa) as [Vaaaaa Vaaaab]. clear Vaaaa.
 destruct (andb_prop _ _ Vaaaaa) as [C1 C2]. clear Vaaaaa.
 destruct (andb_prop _ _ Vaaaab) as [C3 C4]. clear Vaaaab.
 destruct (andb_prop _ _ Vaaab) as [Vaaaba Vaaabb]. clear Vaaab.
 destruct (andb_prop _ _ Vaaaba) as [C5 C6]. clear Vaaaba.
 apply Z.eqb_eq in C6.
 destruct (andb_prop _ _ Vaaabb) as [C7 Vaaabbb]. clear Vaaabb.
 apply Z.eqb_eq in C7.
 destruct (andb_prop _ _ Vaaabbb) as [C8 C9]. clear Vaaabbb.
 apply Z.eqb_eq in C8.
 apply Z.eqb_eq in C9.
 destruct (andb_prop _ _ Vaab) as [Vaaba Vaabb]. clear Vaab.
 destruct (andb_prop _ _ Vaaba) as [Vaabaa Vaabab]. clear Vaaba.
 destruct (andb_prop _ _ Vaabaa) as [C10 C11]. clear Vaabaa.
 apply Z.eqb_eq in C10.
 apply Z.eqb_eq in C11.
 destruct (andb_prop _ _ Vaabab) as [C12 C13]. clear Vaabab.
 destruct (andb_prop _ _ Vaabb) as [Vaabba Vaabbb]. clear Vaabb.
 destruct (andb_prop _ _ Vaabba) as [C14 C15]. clear Vaabba.
 destruct (andb_prop _ _ Vaabbb) as [C16 Vaabbbb]. clear Vaabbb.
 destruct (andb_prop _ _ Vaabbbb) as [C17 C18]. clear Vaabbbb.
 destruct (andb_prop _ _ Vab) as [Vaba Vabb]. clear Vab.
 destruct (andb_prop _ _ Vaba) as [Vabaa Vabab]. clear Vaba.
 destruct (andb_prop _ _ Vabaa) as [Vabaaa Vabaab]. clear Vabaa.
 destruct (andb_prop _ _ Vabaaa) as [C19 C20]. clear Vabaaa.
 destruct (andb_prop _ _ Vabaab) as [C21 C22]. clear Vabaab.
 destruct (andb_prop _ _ Vabab) as [Vababa Vababb]. clear Vabab.
 destruct (andb_prop _ _ Vababa) as [C23 C24]. clear Vababa.
 destruct (andb_prop _ _ Vababb) as [C25 Vababbb]. clear Vababb.
 destruct (andb_prop _ _ Vababbb) as [C26 C27]. clear Vababbb.
 destruct (andb_prop _ _ Vabb) as [Vabba Vabbb]. clear Vabb.
 destruct (andb_prop _ _ Vabba) as [Vabbaa Vabbab]. clear Vabba.
 destruct (andb_prop _ _ Vabbaa) as [C28 C29]. clear Vabbaa.
 destruct (andb_prop _ _ Vabbab) as [C30 C31]. clear Vabbab.
 destruct (andb_prop _ _ Vabbb) as [Vabbba Vabbbb]. clear Vabbb.
 destruct (andb_prop _ _ Vabbba) as [C32 C33]. clear Vabbba.
 destruct (andb_prop _ _ Vabbbb) as [C34 Vabbbbb]. clear Vabbbb.
 destruct (andb_prop _ _ Vabbbbb) as [C35 C36]. clear Vabbbbb.
 destruct (andb_prop _ _ Vb) as [Vba Vbb]. clear Vb.
 destruct (andb_prop _ _ Vba) as [Vbaa Vbab]. clear Vba.
 destruct (andb_prop _ _ Vbaa) as [Vbaaa Vbaab]. clear Vbaa.
 destruct (andb_prop _ _ Vbaaa) as [Vbaaaa Vbaaab]. clear Vbaaa.
 destruct (andb_prop _ _ Vbaaaa) as [C37 C38]. clear Vbaaaa.
 destruct (andb_prop _ _ Vbaaab) as [C39 C40]. clear Vbaaab.
 destruct (andb_prop _ _ Vbaab) as [Vbaaba Vbaabb]. clear Vbaab.
 destruct (andb_prop _ _ Vbaaba) as [C41 C42]. clear Vbaaba.
 destruct (andb_prop _ _ Vbaabb) as [C43 Vbaabbb]. clear Vbaabb.
 destruct (andb_prop _ _ Vbaabbb) as [C44 C45]. clear Vbaabbb.
 destruct (andb_prop _ _ Vbab) as [Vbaba Vbabb]. clear Vbab.
 destruct (andb_prop _ _ Vbaba) as [Vbabaa Vbabab]. clear Vbaba.
 destruct (andb_prop _ _ Vbabaa) as [C46 C47]. clear Vbabaa.
 destruct (andb_prop _ _ Vbabab) as [C48 C49]. clear Vbabab.
 destruct (andb_prop _ _ Vbabb) as [Vbabba Vbabbb]. clear Vbabb.
 destruct (andb_prop _ _ Vbabba) as [C50 C51]. clear Vbabba.
 destruct (andb_prop _ _ Vbabbb) as [C52 Vbabbbb]. clear Vbabbb.
 destruct (andb_prop _ _ Vbabbbb) as [C53 C54]. clear Vbabbbb.
 destruct (andb_prop _ _ Vbb) as [Vbba Vbbb]. clear Vbb.
 destruct (andb_prop _ _ Vbba) as [Vbbaa Vbbab]. clear Vbba.
 destruct (andb_prop _ _ Vbbaa) as [Vbbaaa Vbbaab]. clear Vbbaa.
 destruct (andb_prop _ _ Vbbaaa) as [C55 C56]. clear Vbbaaa.
 destruct (andb_prop _ _ Vbbaab) as [C57 C58]. clear Vbbaab.
 destruct (andb_prop _ _ Vbbab) as [Vbbaba Vbbabb]. clear Vbbab.
 destruct (andb_prop _ _ Vbbaba) as [C59 C60]. clear Vbbaba.
 destruct (andb_prop _ _ Vbbabb) as [C61 Vbbabbb]. clear Vbbabb.
 destruct (andb_prop _ _ Vbbabbb) as [C62 C63]. clear Vbbabbb.
 destruct (andb_prop _ _ Vbbb) as [Vbbba Vbbbb]. clear Vbbb.
 destruct (andb_prop _ _ Vbbba) as [Vbbbaa Vbbbab]. clear Vbbba.
 destruct (andb_prop _ _ Vbbbaa) as [C64 C65]. clear Vbbbaa.
 destruct (andb_prop _ _ Vbbbab) as [C66 C67]. clear Vbbbab.
 destruct (andb_prop _ _ Vbbbb) as [Vbbbba Vbbbbb]. clear Vbbbb.
 destruct (andb_prop _ _ Vbbbba) as [C68 C69]. clear Vbbbba.
 destruct (andb_prop _ _ Vbbbbb) as [C70 Vbbbbbb]. clear Vbbbbb.
 destruct (andb_prop _ _ Vbbbbbb) as [C71 C72]. clear Vbbbbbb.

 unfold PipelineWriteDc.returned in Ok. rewrite (proj2 (PipelineWriteDc.linked_q _ Q)) in Ok.
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ (drive_ok _ _ _ _ C34))) as T0.
 pose proof (tap_bit _ _ H _ _ _ (width_ok _ _ _ C39)) as T1.
 pose proof (tap_bit _ _ H _ _ _ (width_ok _ _ _ C41)) as T2.
 fold p in Ok,Hit,J0. rewrite Ok in T0. rewrite Hit in T1. rewrite J0 in T2.
 pose proof (logical _ _ H _ _ _ true true (drive_ok _ _ _ _ C38) T0 T1) as T3.
 unfold wiretest in C36,C40. unfold mux4 in C45,C43.
 pose proof (logical _ _ H _ _ _ true true (drive_ok _ _ _ _ C40) T3 T2) as D.
 pose proof (mux d st H _ _ _ 4 _ _ _ true 6 _ (drive_ok _ _ _ _ C45) ltac:(lia) D
       ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ (drive_ok _ _ _ _ C43)))) as S0.
 pose proof (flag_off _ _ H _ (width_of _ _ _ (drive_ok _ _ _ _ C36)) No) as Off.
 pose proof (literal d st H _ _ _ 4 _ 6 C46 ltac:(lia) Off S0) as T.
 pose proof (NpcDeepLdResponse.unequal d st H _ _ _ 4 6 C47 ltac:(lia) ltac:(lia) T) as X.
 split;[exact (same_value _ _ H _ _ (width_of _ _ _ (drive_ok _ _ _ _ C46)) T)|].
 rewrite <-C11. exact (off_value _ _ _ X).
Qed.
Lemma later d st q:observed d st -> 0<=q<64 -> writing st q=false ->
 word st (id (wires q 26%nat))=6 ->
 word st (id (NpcDeepLdGate.earlier (NpcDeepLdGate.route q)))<>9.
Proof.
 intros H Q W S.
 pose proof (NpcDeepLdWires.verified _ Q) as V. unfold NpcDeepLdWires.check in V. set (p:=wires q) in *.
 destruct (andb_prop _ _ V) as [Va Vb]. clear V.
 destruct (andb_prop _ _ Va) as [Vaa Vab]. clear Va.
 destruct (andb_prop _ _ Vaa) as [Vaaa Vaab]. clear Vaa.
 destruct (andb_prop _ _ Vaaa) as [Vaaaa Vaaab]. clear Vaaa.
 destruct (andb_prop _ _ Vaaaa) as [Vaaaaa Vaaaab]. clear Vaaaa.
 destruct (andb_prop _ _ Vaaaaa) as [C1 C2]. clear Vaaaaa.
 destruct (andb_prop _ _ Vaaaab) as [C3 C4]. clear Vaaaab.
 destruct (andb_prop _ _ Vaaab) as [Vaaaba Vaaabb]. clear Vaaab.
 destruct (andb_prop _ _ Vaaaba) as [C5 C6]. clear Vaaaba.
 apply Z.eqb_eq in C6.
 destruct (andb_prop _ _ Vaaabb) as [_ Vaaabbb]. clear Vaaabb.
 destruct (andb_prop _ _ Vaaabbb) as [_ C9]. clear Vaaabbb.
 apply Z.eqb_eq in C9.
 destruct (andb_prop _ _ Vaab) as [Vaaba _]. clear Vaab.
 destruct (andb_prop _ _ Vaaba) as [Vaabaa _]. clear Vaaba.
 destruct (andb_prop _ _ Vaabaa) as [C10 _]. clear Vaabaa.
 apply Z.eqb_eq in C10.
 destruct (andb_prop _ _ Vab) as [Vaba Vabb]. clear Vab.
 destruct (andb_prop _ _ Vaba) as [Vabaa Vabab]. clear Vaba.
 destruct (andb_prop _ _ Vabaa) as [_ Vabaab]. clear Vabaa.
 destruct (andb_prop _ _ Vabaab) as [C21 _]. clear Vabaab.
 destruct (andb_prop _ _ Vabab) as [Vababa _]. clear Vabab.
 destruct (andb_prop _ _ Vababa) as [C23 _]. clear Vababa.
 destruct (andb_prop _ _ Vabb) as [Vabba Vabbb]. clear Vabb.
 destruct (andb_prop _ _ Vabba) as [Vabbaa _]. clear Vabba.
 destruct (andb_prop _ _ Vabbaa) as [_ C29]. clear Vabbaa.
 destruct (andb_prop _ _ Vabbb) as [_ Vabbbb]. clear Vabbb.
 destruct (andb_prop _ _ Vabbbb) as [C34 Vabbbbb]. clear Vabbbb.
 destruct (andb_prop _ _ Vabbbbb) as [_ C36]. clear Vabbbbb.
 destruct (andb_prop _ _ Vb) as [Vba Vbb]. clear Vb.
 destruct (andb_prop _ _ Vba) as [Vbaa Vbab]. clear Vba.
 destruct (andb_prop _ _ Vbaa) as [Vbaaa Vbaab]. clear Vbaa.
 destruct (andb_prop _ _ Vbaaa) as [Vbaaaa Vbaaab]. clear Vbaaa.
 destruct (andb_prop _ _ Vbaaaa) as [_ C38]. clear Vbaaaa.
 destruct (andb_prop _ _ Vbaaab) as [C39 C40]. clear Vbaaab.
 destruct (andb_prop _ _ Vbaab) as [Vbaaba Vbaabb]. clear Vbaab.
 destruct (andb_prop _ _ Vbaaba) as [C41 C42]. clear Vbaaba.
 destruct (andb_prop _ _ Vbaabb) as [C43 Vbaabbb]. clear Vbaabb.
 destruct (andb_prop _ _ Vbaabbb) as [C44 C45]. clear Vbaabbb.
 destruct (andb_prop _ _ Vbab) as [Vbaba Vbabb]. clear Vbab.
 destruct (andb_prop _ _ Vbaba) as [Vbabaa Vbabab]. clear Vbaba.
 destruct (andb_prop _ _ Vbabaa) as [C46 _]. clear Vbabaa.
 destruct (andb_prop _ _ Vbabab) as [C48 C49]. clear Vbabab.
 destruct (andb_prop _ _ Vbabb) as [Vbabba Vbabbb]. clear Vbabb.
 destruct (andb_prop _ _ Vbabba) as [C50 C51]. clear Vbabba.
 destruct (andb_prop _ _ Vbabbb) as [C52 Vbabbbb]. clear Vbabbb.
 destruct (andb_prop _ _ Vbabbbb) as [C53 C54]. clear Vbabbbb.
 destruct (andb_prop _ _ Vbb) as [Vbba Vbbb]. clear Vbb.
 destruct (andb_prop _ _ Vbba) as [Vbbaa Vbbab]. clear Vbba.
 destruct (andb_prop _ _ Vbbaa) as [Vbbaaa Vbbaab]. clear Vbbaa.
 destruct (andb_prop _ _ Vbbaaa) as [C55 C56]. clear Vbbaaa.
 destruct (andb_prop _ _ Vbbaab) as [C57 C58]. clear Vbbaab.
 destruct (andb_prop _ _ Vbbab) as [Vbbaba Vbbabb]. clear Vbbab.
 destruct (andb_prop _ _ Vbbaba) as [C59 C60]. clear Vbbaba.
 destruct (andb_prop _ _ Vbbabb) as [C61 Vbbabbb]. clear Vbbabb.
 destruct (andb_prop _ _ Vbbabbb) as [C62 C63]. clear Vbbabbb.
 destruct (andb_prop _ _ Vbbb) as [Vbbba Vbbbb]. clear Vbbb.
 destruct (andb_prop _ _ Vbbba) as [Vbbbaa Vbbbab]. clear Vbbba.
 destruct (andb_prop _ _ Vbbbaa) as [C64 C65]. clear Vbbbaa.
 destruct (andb_prop _ _ Vbbbab) as [C66 C67]. clear Vbbbab.
 destruct (andb_prop _ _ Vbbbb) as [Vbbbba Vbbbbb]. clear Vbbbb.
 destruct (andb_prop _ _ Vbbbba) as [C68 C69]. clear Vbbbba.
 destruct (andb_prop _ _ Vbbbbb) as [C70 Vbbbbbb]. clear Vbbbbb.
 destruct (andb_prop _ _ Vbbbbbb) as [C71 C72]. clear Vbbbbbb.


 pose proof (status d st H (p 26%nat) 6 (width_of _ _ _ (drive_ok _ _ _ _ C46)) S) as H358767.
 assert (Nx:(6:Z)<>10) by lia.
 pose proof (tap d st H (p 18%nat) q (width_ok _ _ _ C4) Q ltac:(rewrite C9;exact W)) as H282486.
 pose proof (literal d st H _ _ _ 0 _ _ C48 ltac:(lia) H282486 H358767) as H129682.
 pose proof (andl d st H _ _ _ _ C49 C50 H282486) as H129775.
 pose proof (andl d st H _ _ _ _ C51 C52 H129775) as H129776.
 pose proof (andl d st H _ _ _ _ C53 C54 H129776) as H129778.
 pose proof (andl d st H _ _ _ _ C55 C56 H129778) as H129780.
 pose proof (andl d st H _ _ _ _ C57 C58 H129780) as H129782.
 pose proof (branch d st H _ _ _ _ _ _ C59 C60 H129782 H129682) as H358736.
 pose proof (PipelineWriteState.unequal d st H _ _ _ 10 _ C61 Nx ltac:(lia) H358736) as H129788.
 pose proof (andl d st H _ _ _ _ C62 C63 H129788) as H129792.
 pose proof (andl d st H _ _ _ _ C64 C65 H129792) as H129796.
 pose proof (literal d st H _ _ _ 6 _ _ C66 ltac:(lia) H129796 H358736) as H358735.
 pose proof (PipelineWriteState.unequal d st H _ _ _ 10 _ C67 Nx ltac:(lia) H358735) as H129830.
 pose proof (andr d st H _ _ _ _ C68 C69 H129830) as H129831.
 pose proof (literal d st H _ _ _ 5 _ _ C70 ltac:(lia) H129831 H358735) as H129829.
 pose proof (tap_bit _ _ H _ _ _ (width_ok _ _ _ C2)) as H129973.
 unfold mux4 in C71. apply drive_ok in C71.
 pose proof (mux d st H _ _ _ 4 _ _ _ _ 2 _ C71 ltac:(lia) H129973
   ltac:(split;[lia|reflexivity]) H129829) as H129835.

 destruct (ReadZero.bool1 _ (proj1 (good_tap _ _ H 1 (ReadZero.t (p 1%nat) 64 q) ltac:(lia)
    ltac:(split;[exact (width_ok _ _ _ C3)|cbn [ReadZero.t offset size];lia])))) as [v E].
 pose proof (proj2 (good_tap _ _ H 1 (ReadZero.t (p 1%nat) 64 q) ltac:(lia)
    ltac:(split;[exact (width_ok _ _ _ C3)|cbn [ReadZero.t offset size];lia]))) as G. rewrite E in G.
 rewrite <-C10,(ExLoadResponse.conditional _ _ H _ 4 _ _ _ v 8 _ ltac:(lia)
    (drive_ok _ _ _ _ C72) G ltac:(split;[lia|reflexivity]) H129835).
 destruct v,(flag st (id (p 3%nat)));lia.
Qed.
Lemma free init env s p q i:DutTrace.legal init env s (S p) -> 0<=q<64 -> (14<=i<18)%nat ->
 let st:=fst(s p) in state (fst(s(S p))) q=9 -> PipelineLoadWordMux.cached st q=true ->
 PipelineLoadSelect.selected st q i -> flag st (NpcDeepLdIqLsuHasData.selected i)=false.
Proof.
 intros M Q I st V Cache Sel.
 destruct (ExLoadMux.frame _ _ _ _ (DutEdge.previous _ _ _ _ M)) as [d [H U]]. fold st in H,U.
 destruct (flag st (NpcDeepLdIqLsuHasData.selected i)) eqn:E;[|reflexivity].
 assert (Y:flag st (id (wires q 50%nat))=true).
 { unfold flag in *. rewrite <-(proj1 (PipelineLoadHeldPort.verified q Q)),(PipelineLoadHeldPort.picked _ _ _ 17%nat i H Q ltac:(lia) Sel). exact E. }
 pose proof (PipelineLoadNoTakeCache.source _ _ _ H Q Cache) as Source.
 assert (No:PipelineLoadWordMux.device st q=false).
 { destruct (PipelineLoadWordMux.device st q) eqn:D;[|reflexivity]. pose proof (PipelineLoadDevicePort.active _ _ _ H Q D). lia. }
 pose proof (PipelineLoadEntry.idle _ _ _ H Q ltac:(unfold PipelineLoadEntry.buffered;lia) No) as W.
 destruct (stage _ _ _ H Q Cache Y) as [A B].
 pose proof (later _ _ _ H Q W A) as Z.
 assert (R:NpcDeepLdState.busy (fst(s(S p))) q=true) by (unfold NpcDeepLdState.busy;unfold state in V;rewrite V;reflexivity).
 pose proof (proj2 (NpcDeepLdState.step _ _ _ _ _ M Q R)) as T.
 change (state (fst(s(S p))) q=word st (id (NpcDeepLdGate.incoming q))) in T.
 rewrite (NpcDeepLdFlush.forward _ _ H _ Q),V in T.
 unfold NpcDeepLdFlush.value_in in T. rewrite (proj2 (proj2 (NpcDeepLdFlush.alive_reset _ _ H _ Q))),B in T.
 destruct (NpcDeepLdFlush.replay st q),(NpcDeepLdFlush.killed st q),(LdOwnerUpdate.allocated st q);cbn [andb] in T;lia.
Qed.
End PipelineLoadHeldContention.
