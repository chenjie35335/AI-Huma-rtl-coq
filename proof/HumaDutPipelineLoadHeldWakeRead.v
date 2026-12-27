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
From Huma Require Import HumaDutNpcDeepLdWrite HumaDutNpcDeepLdMask.
Module PipelineLoadHeldWakeRead.
Import PipelineLoadHeldWakeBus PipelineLoadHeldMux PipelineLoadRawBypass.
Lemma gate d st q:observed d st -> 0<=q<64 -> NpcDeepLdFlush.waking st q=true ->
 Z.testbit (word st (PipelineLoadWakePins.ew q)) 32=true -> flag st (id (guard (rp (path_at q))))=true.
Proof.
 intros H Q W X.
 pose proof (proj1 (forallb_forall _ _) PipelineLoadWakeCapture.cert (Z.to_nat q) ltac:(apply in_seq;lia)) as A.
 unfold PipelineLoadWakeCapture.test in A. rewrite Z2Nat.id in A by lia. cbv zeta in A.
 rewrite !andb_true_iff,Z.eqb_eq in A. destruct A as [[_ B] D].
 destruct (NpcDeepLdGate.valid _ Q) as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&K&_).
 unfold PipelineLoadWakeCapture.lookup in B,D.
 pose proof (logical _ _ H _ _ _ _ _ (drive_ok _ _ _ _ D)
   (tap_bit _ _ H _ _ _ (width_of _ _ _ K))
   (RobFlags.bit_at _ _ H (t (PipelineLoadWakeCapture.ew_pin q) 43 32)
      ltac:(split;[exact (width_ok _ _ _ B)|cbn [t offset size];lia]))) as T.
 rewrite (ReadRoute.bit_value _ _ _ _ T).
 unfold NpcDeepLdFlush.waking in W. rewrite W.
 change ((bitSlice (word st (id (PipelineLoadWakeCapture.ew_pin q))) 32 (32+1)=?1)=true).
 pose proof (PipelineLoadHeldWakeBus.pins q Q) as V.
 unfold PipelineLoadHeldWakePins.test in V. cbv zeta in V.
 do 9 (apply andb_prop in V as [V _]).
 pose proof (proj1 (Z.eqb_eq _ _) (proj2 (andb_prop _ _ V))) as E.
 rewrite E,Reclaim.extract,X by lia. reflexivity.
Qed.
Record waking st q:=Mode {
 enabled:awake st q=true;
 normal:PipelineLoadWordMux.device st q=false;
 quiet:PipelineLoadWordMux.cached st q=false;
 other:NpcDeepLdKeep.state st q<>9 }.
Lemma result init env s t q:DutTrace.legal init env s (S t) -> 0<=q<64 ->
 let st:=fst(s t) in waking st q -> NpcDeepLdIqLsuDataGate.ordinary (fst(s(S t))) q ->
 Z.testbit (word st (PipelineLoadWakePins.ew q)) 32=true /\
 NpcDeepLdIqLsuBank.val st q 10%nat=PipelineLoadHeldWakeBus.value st q /\
 PipelineLoadWordBank.read st q=PipelineLoadRealign.position (source st q) (word st (LdOwnerRead.ff q 21)).
Proof.
 intros L Q st [A D C N] V. destruct (ExLoadMux.frame _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [g [H U]].
 fold st in H,U.
 pose proof (PipelineLoadHeldWakeBus.data _ _ _ H U Q) as [M Z].
 pose proof (eq_trans (eq_sym M) A) as W.
 pose proof (PipelineLoadHeldWindow.sent _ _ V) as G.
 pose proof (PipelineLoadEntryPf.prior _ _ _ _ _ L Q G ltac:(unfold NpcDeepLdIqLsuDataGate.ordinary in V;unfold PipelineLoadEntry.buffered;tauto)) as Before.
 assert (B:NpcDeepLdKeep.writing st q=false).
 { destruct (NpcDeepLdKeep.writing st q) eqn:Y;[|reflexivity].
   pose proof (NpcDeepLdResponse.response _ _ H _ Q Y) as F.
   unfold NpcDeepLdResponse.returning in F. cbv zeta in F. rewrite !orb_true_iff,!Z.eqb_eq in F.
   exfalso. destruct F as [[X|X]|X];[| |contradiction].
   - pose proof (PipelineLoadHeldStep.inactive _ _ _ _ _ (DutEdge.previous _ _ _ _ L) Q (or_introl X)) as Y0.
     destruct (PipelineLoadHeldStep.closed _ _ _ H U Q (or_introl X)) as [_ [_ P]].
     rewrite (proj2 (proj2 (NpcDeepLdFlush.alive_reset _ _ H _ Q))),P in W. discriminate.
   - pose proof (NpcDeepLdWrite.actual _ _ H _ Q) as J. rewrite J in Y.
     exfalso. apply existsb_exists in Y as (c&I&F). unfold NpcDeepLdMask.matched in F.
     rewrite andb_true_iff,Z.eqb_eq in F. destruct F as [F Eq]. rewrite <-Eq in X,N,D,Q.
     destruct (flag st (id (ExLoadQueue.live_in (NpcDeepLdMask.data c)))) eqn:E.
     + apply (NpcDeepLdIqLsuWbp.masked _ _ _ (NpcDeepLdMask.data c) H Q N ltac:(change (In (NpcDeepLdMask.data c) (map NpcDeepLdMask.data NpcDeepLdMask.ports));now apply in_map) E).
       unfold ExLoadQueue.address. now rewrite E.
     + pose proof (PipelineLoadDeviceSeen.route _ _ H _ I F E) as X0.
       unfold PipelineLoadDeviceSeen.queued in X0. rewrite D,orb_false_r,Z.eqb_eq in X0. lia. }
 pose proof (proj2 (NpcDeepLdState.step _ _ _ _ _ L Q (proj1 (andb_prop _ _ G)))) as R.
 change (NpcDeepLdKeep.state (fst(s(S t))) q=word st (id (NpcDeepLdGate.incoming q))) in R.
 rewrite (NpcDeepLdFlush.forward _ _ H _ Q) in R.
 assert (T:PipelineLoadWakeGo.target (NpcDeepLdFlush.value_in st q)) by
  (rewrite <-R;unfold PipelineLoadWakeGo.target;unfold NpcDeepLdIqLsuDataGate.ordinary in V;tauto).
 pose proof (PipelineLoadWakeSet.res _ _ _ H U Q (PipelineLoadWakeGo.written _ _ _ H U Q B W T)) as X.
 split;[exact X|].
 split;[exact (Z A (PipelineLoadHeldRetry.retry _ _ _ H U Q B W T) X)|].
 pose proof (proj1 (forallb_forall _ _) checked (Z.to_nat q) ltac:(apply in_seq;lia)) as Y.
 unfold test in Y. rewrite Z2Nat.id in Y by lia. cbv zeta in Y.
 rewrite !andb_true_iff in Y. destruct Y as [[[[[[[[P P1] P2] _] _] _] _] _] P3].
 apply Z.eqb_eq in P3.
 destruct (PipelineLoadTake.controls _ _ _ H Q) as [Dev Cache].
 rewrite (PipelineLoadWordPins.value _ _ Q),<-P3,(PipelineLoadFwdMux.pass _ _ H _ _ _ P),Dev,D,
  (PipelineLoadFwdMux.pass _ _ H _ _ _ P1),Cache,C,(PipelineLoadFwdMux.pass _ _ H _ _ _ P2),(gate _ _ _ H Q W X).
 pose proof (PipelineLoadHeldWakeBus.pins q Q) as V0. unfold PipelineLoadHeldWakePins.test in V0. cbv zeta in V0.
 do 10 (apply andb_prop in V0 as [V0 _]).
 rewrite <- (proj1 (Z.eqb_eq _ _) (proj2 (andb_prop _ _ V0))).
 exact (PipelineLoadHeldWakeBus.position _ _ _ H Q).
Qed.
End PipelineLoadHeldWakeRead.
