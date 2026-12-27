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
From Huma Require Import HumaDutExLoadResponse HumaDutPack.
From Huma Require Import HumaDutGuard.
Module PipelineLoadHeldMm.
Import ReadZero NpcBankCheck NpcDeepLdEval NpcDeepLdKeep NpcDeepLdResponse NpcDeepLdWires
 NpcDeepLdIqLsuDataPins PipelineLoadSaved.
Local Opaque wires port regdata.
Lemma idle d st q: observed d st -> routed d st -> 0<=q<64 -> state st q=8 ->
 PipelineLoadHeldMux.awake st q=false.
Proof.
 intros H R Q X.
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
 pose proof (status d st H (p 41%nat) (state st q) (width_ok _ _ _ C1) ltac:(rewrite C6;reflexivity)) as H245642.

 unfold wiretest in C21. unfold mux4 in C23.
 pose proof (mux _ _ H _ _ _ _ _ _ _ _ 6 (state st q) (drive_ok _ _ _ _ C23) ltac:(lia)
    (tap_bit _ _ H _ _ _ (width_of _ _ _ (drive_ok _ _ _ _ C21))) ltac:(split;[lia|reflexivity]) H245642) as H358781.

 pose proof (unequal d st H _ _ _ 2 (if flag st (id (p 38%nat)) then 6 else state st q) C24 ltac:(destruct (flag st (id (p 38%nat)));lia) ltac:(lia) H358781) as H129656.
 pose proof (andr d st H _ _ _ _ C25 C26 H129656) as H129658.
 pose proof (andl d st H _ _ _ _ C27 C28 H129658) as H129660.
 pose proof (branch d st H _ _ _ _ _ _ C29 C30 H129660 H358781) as H358780.
 pose proof (unequal d st H _ _ _ 3 (if flag st (id (p 38%nat)) then 6 else state st q) C31 ltac:(destruct (flag st (id (p 38%nat)));lia) ltac:(lia) H358780) as H129662.
 pose proof (andr d st H _ _ _ _ C32 C33 H129662) as H129663.
 pose proof (andl d st H _ _ _ _ C34 C35 H129663) as H129666.
 pose proof (andl d st H _ _ _ _ C36 C37 H129666) as H129668.
 pose proof (andl d st H _ _ _ _ C38 C39 H129666) as H129670.
 pose proof (andl d st H _ _ _ _ C40 C41 H129670) as H129669.
 pose proof (literal d st H _ _ _ 9 _ _ C42 ltac:(lia) H129670 H358780) as H358770.
 pose proof (filler d st H _ _ _ _ _ _ R C43 C44 H129669 H358770) as H358771.
 pose proof (literal d st H _ _ _ 6 _ _ C45 ltac:(lia) H129669 H358771) as H358772.
 pose proof (literal d st H _ _ _ 4 _ _ C46 ltac:(lia) H129668 H358772) as H358767.
 pose proof (unequal d st H _ _ _ 4 (if flag st (id (p 38%nat)) then 6 else state st q) C47 ltac:(destruct (flag st (id (p 38%nat)));lia) ltac:(lia) H358767) as H129937.
 pose proof (NpcDeepLdIqLsuDataPins.correct q Q) as Z.
 unfold NpcDeepLdIqLsuDataPins.data in Z. rewrite Z2Nat.id in Z by lia. cbv zeta in Z.
 do 2 (destruct (andb_prop _ _ Z) as [T _]; clear Z; rename T into Z).
 destruct (andb_prop _ _ Z) as [_ G].
 destruct (andb_prop _ _ G) as [G1 _]. destruct (andb_prop _ _ G1) as [G2 _].
 destruct (andb_prop _ _ G2) as [Y J].
 exact (off_value _ _ _ (andl _ _ H _ _ _ _ Y J H129937)).
Qed.
Lemma data d st q: observed d st -> routed d st -> 0<=q<64 -> PipelineLoadWordMux.device st q=true ->
 PipelineLoadHeldExact.original st q=word st 268370.
Proof.
 intros H R Q M. pose proof (PipelineLoadDevicePort.active _ _ _ H Q M) as S.
 unfold PipelineLoadHeldExact.original. rewrite S,(idle _ _ _ H R Q S).
 change (word st (id (port q 3%nat))=word st 268370).
 pose proof (proj1 (forallb_forall _ _) PipelineLoadSaved.all (Z.to_nat q) ltac:(apply in_seq;lia)) as T.
 unfold pins in T. rewrite Z2Nat.id in T by lia. cbv zeta in T.
 rewrite !andb_true_iff,!Z.eqb_eq in T. destruct T as [[A D] E].
 pose proof (NpcDeepLdIqLsuDataPins.correct q Q) as C.
 unfold data in C. rewrite Z2Nat.id in C by lia. cbv zeta in C.
 do 3 (destruct (andb_prop _ _ C) as [C0 _]; clear C; rename C0 into C).
 destruct (andb_prop _ _ C) as [F G].
 destruct (andb_prop _ _ F) as [F0 _]. destruct (andb_prop _ _ F0) as [_ A3].
 destruct (andb_prop _ _ G) as [G0 A8]. destruct (andb_prop _ _ G0) as [_ A7].
 pose proof (tap_bit _ _ H _ _ _ (available q Q)) as Bit.
 change (PhysicalGuard.read d st (id (mm q)) (flag st (id (mm q)))) in Bit.
 change (flag st (id (mm q))=true) in M. rewrite M,A in Bit.
 rewrite (ExLoadResponse.conditional _ _ H _ 32 _ _ _ true _ _ ltac:(lia) (drive_ok _ _ _ _ A3) Bit
  (PhysicalPc.get _ _ H _ _ _ _ (width_ok _ _ _ A7)) (PhysicalPc.get _ _ H _ _ _ _ (width_ok _ _ _ A8))),D.
 reflexivity.
Qed.
End PipelineLoadHeldMm.
