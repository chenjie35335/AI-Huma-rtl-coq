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
From Huma Require Import HumaDutPipelineLoadHeldStage HumaDutPipelineLoadHeldLatePins HumaDutPipelineLoadHeldCache.
Module PipelineLoadHeldLate.
Import PipelineLoadShifted NpcDeepLdIqLsuDataPins PipelineLoadHeldCache PipelineLoadHeldLatePins PipelineLoadWakeSetPins.
Local Opaque pin row PipelineLoadHeldWakePins.row.
Lemma certify p:audit PipelineLoadRawBypass.cached (ResultCheck.cache active) p=true -> path p.
Proof.
 unfold audit. rewrite !andb_true_iff. intros [[[[[[[[A B] C] D] E] F] G] U] V].
 unfold PipelineLoadRawBypass.cached in U. rewrite byinput_ok in U.
 exact (conj (proper_ok _ _ _ A) (conj (proper_ok _ _ _ B) (conj (width_ok _ _ _ C)
   (conj (drive_ok _ _ _ _ D) (conj (drive_ok _ _ _ _ E) (conj (drive_ok _ _ _ _ F)
    (conj (drive_ok _ _ _ _ G) (conj U (drive_ok _ _ _ _ V))))))))).
Qed.
Definition early st q:=flag st (id (pin q 0%nat 1%nat)).
Lemma valid d st q code:observed d st -> routed d st -> 0<=q<64 ->
 LoadHistory.loads code=true -> ExLoadAgUpdate.stored st q=LoadHistory.funct3 code ->
 early st q=false -> Z.testbit (word st (PipelineLoadWakePins.ew q)) 32=true ->
 PipelineLoadHeldWakeBus.value st q=PipelineLoadExtract.extract code (PipelineLoadHeldWakeBus.source st q mod 2^32).
Proof.
 intros H U Q K F E V.
 pose proof (proj1 (forallb_forall _ _) PipelineLoadHeldLatePins.checked (Z.to_nat q) ltac:(apply in_seq;lia)) as T.
 unfold PipelineLoadHeldLatePins.test in T. rewrite Z2Nat.id in T by lia. cbv zeta in T.
 destruct (andb_prop _ _ T) as [Tx D5]. clear T. rename Tx into T.
 destruct (andb_prop _ _ T) as [Tx D4]. clear T. rename Tx into T.
 destruct (andb_prop _ _ T) as [Tx D3]. clear T. rename Tx into T.
 destruct (andb_prop _ _ T) as [Tx D2]. clear T. rename Tx into T.
 destruct (andb_prop _ _ T) as [Tx D1]. clear T. rename Tx into T.
 destruct (andb_prop _ _ T) as [Tx Late]. clear T. rename Tx into T.
 destruct (andb_prop _ _ T) as [Tx Root]. clear T. rename Tx into T.
 destruct (andb_prop _ _ T) as [Tx I5]. clear T. rename Tx into T.
 destruct (andb_prop _ _ T) as [Tx I4]. clear T. rename Tx into T.
 destruct (andb_prop _ _ T) as [Tx I3]. clear T. rename Tx into T.
 destruct (andb_prop _ _ T) as [Tx I2]. clear T. rename Tx into T.
 destruct (andb_prop _ _ T) as [Tx I1]. clear T. rename Tx into T.
 destruct (andb_prop _ _ T) as [Tx WD]. clear T. rename Tx into T.
 destruct (andb_prop _ _ T) as [Tx WA]. clear T. rename Tx into T.
 destruct (andb_prop _ _ T) as [Tx WE]. clear T. rename Tx into T.
 destruct (andb_prop _ _ T) as [Tx W37]. clear T. rename Tx into T.
 destruct (andb_prop _ _ T) as [Tx W35]. clear T. rename Tx into T.
 destruct (andb_prop _ _ T) as [Tx W25]. clear T. rename Tx into T.
 destruct (andb_prop _ _ T) as [Tx W9]. clear T. rename Tx into T.
 destruct (andb_prop _ _ T) as [Tx W8]. clear T. rename Tx into T.
 destruct (andb_prop _ _ T) as [Tx W1]. clear T. rename Tx into T.
 destruct (andb_prop _ _ T) as [Tx N]. clear T. rename Tx into T.
 destruct (andb_prop _ _ T) as [Tx OD]. clear T. rename Tx into T.
 destruct (andb_prop _ _ T) as [Tx MD]. clear T. rename Tx into T.
 destruct (andb_prop _ _ T) as [Tx OA]. clear T. rename Tx into T.
 destruct (andb_prop _ _ T) as [Tx MA]. clear T. rename Tx into T.
 destruct (andb_prop _ _ T) as [Tx D]. clear T. rename Tx into T.
 rename T into A.
 apply Z.eqb_eq in MA,OA,MD,OD. unfold mux in Root,Late,D1,D2,D3,D4,D5.
 apply drive_ok in Root,Late,D1,D2,D3,D4,D5.
 apply width_ok in W1,W8,W9,W25,W35,W37,WE,WA,WD,N.
 pose proof (proj1 (forallb_forall _ _) PipelineLoadWakeSet.root (Z.to_nat q) ltac:(apply in_seq;lia)) as R.
 cbv beta zeta in R. rewrite Z2Nat.id,Z.eqb_eq in R by lia. unfold PipelineLoadWakeSet.ew in R.
 unfold PipelineLoadHeldWakeBus.value. rewrite R in V |- *.
 refine (PipelineLoadHeldStage.layer d st H U _ _ _ _ (verified q 0%nat Q ltac:(lia)) (fun _=>N) _ _ V).
 2:{ intros _ J. unfold early in E. rewrite E in J. discriminate. }
 intro B. change (flag st (id (pin q 0%nat 1%nat))=false) in B.
 unfold PipelineLoadHeldWakeBus.source.
 rewrite (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) Root
  (tap_bit _ _ H _ _ _ W1) (PhysicalPc.get _ _ H _ _ _ _ WE) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ Late))),B,
  (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) Late
  (tap_bit _ _ H _ _ _ W8) (PhysicalPc.get _ _ H _ _ _ _ WA) (PhysicalPc.get _ _ H _ _ _ _ WD)).
 split.
 - intros X Y Z. rewrite X,(Z.mod_small _ _ (proj1 (PhysicalPc.get _ _ H _ _ _ _ WA))).
   pose proof (tap_bit _ _ H _ _ _ W8) as G. rewrite X in G.
   pose proof (tap_bit _ _ H _ _ _ W25) as J. rewrite Y in J.
   pose proof (tap_bit _ _ H _ _ _ W35) as L. rewrite Z in L.
   pose proof (certify _ A) as P. pose proof P as (_&_&_&_&_&_&_&_&Result).
   rewrite (PipelineLoadFallback.pass _ _ H U _ 32 _ _ _ ltac:(lia) I1 D1 (width_of _ _ _ D2) G),
     (PipelineLoadFallback.pass _ _ H U _ 32 _ _ _ ltac:(lia) I2 D2 (width_of _ _ _ D3) J),
     (PipelineLoadFallback.pass _ _ H U _ 32 _ _ _ ltac:(lia) I3 D3 (width_of _ _ _ Result) L).
   apply (PipelineLoadExpand.operation d st _ _ H U P ltac:(lia) K).
   unfold PipelineLoadExpand.f3. rewrite OA,MA,bitSlice_alt by lia. unfold bitSlice'. rewrite Z.div_1_r. exact F.
 - intros X Y Z. rewrite X,(Z.mod_small _ _ (proj1 (PhysicalPc.get _ _ H _ _ _ _ WD))).
   pose proof (tap_bit _ _ H _ _ _ W9) as J. rewrite Y in J.
   pose proof (tap_bit _ _ H _ _ _ W37) as L. rewrite Z in L.
   pose proof (certify _ D) as P. pose proof P as (_&_&_&_&_&_&_&_&Result).
   rewrite (PipelineLoadFallback.pass _ _ H U _ 32 _ _ _ ltac:(lia) I4 D4 (width_of _ _ _ D5) J),
     (PipelineLoadFallback.pass _ _ H U _ 32 _ _ _ ltac:(lia) I5 D5 (width_of _ _ _ Result) L).
   apply (PipelineLoadExpand.operation d st _ _ H U P ltac:(lia) K).
   unfold PipelineLoadExpand.f3. rewrite OD,MD,bitSlice_alt by lia. unfold bitSlice'. rewrite Z.div_1_r. exact F.
Qed.
End PipelineLoadHeldLate.
