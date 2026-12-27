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
Module PipelineLoadHeldWakeBus.
Import PipelineLoadDevice PipelineLoadHeldWakePins PipelineLoadHeldMux NpcDeepLdIqLsuDataPins.
Local Opaque row port PipelineLoadRawBypass.path_at PipelineLoadWakeCapture.ew_pin NpcDeepLdGate.route PipelineWriteParkPins.pin.
Definition source st q:=word st (id (raw (row q))).
Definition value st q:=bitSlice (word st (PipelineLoadWakePins.ew q)) 0 32.
Section Circuit.
Variables (d st:State) (q:Z).
Hypotheses (H:observed d st) (U:routed d st) (Q:0<=q<64).
Lemma pins:test (ResultCheck.cache active) q=true.
Proof.
 pose proof (proj1 (forallb_forall _ _) PipelineLoadHeldWakePins.checked (Z.to_nat q) ltac:(apply in_seq;lia)) as V.
 cbv beta in V. now rewrite Z2Nat.id in V by lia.
Qed.
Lemma data:awake st q=NpcDeepLdFlush.waking st q /\
 (awake st q=true -> flag st (id (PipelineWriteParkPins.pin q 9%nat))=true ->
 Z.testbit (word st (PipelineLoadWakePins.ew q)) 32=true ->
 NpcDeepLdIqLsuBank.val st q 10%nat=value st q).
Proof.
 pose proof pins as V. unfold test in V. cbv zeta in V.
 destruct (andb_prop _ _ V) as [Vx _]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx D3]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx D2]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx D1]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx S]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx I2]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx I1]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx R]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx W]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx Ew]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx P]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx Awake]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx Cause]. clear V. rename Vx into V.
 destruct (andb_prop _ _ V) as [Vx D0]. clear V. rename Vx into V.
 apply Z.eqb_eq in Awake,Cause,Ew.
 split;[unfold awake,NpcDeepLdFlush.waking;now rewrite Awake|].
 intros A C T. unfold awake in A.
 pose proof (NpcDeepLdIqLsuDataPins.correct q Q) as Z.
 unfold NpcDeepLdIqLsuDataPins.data in Z. rewrite Z2Nat.id in Z by lia. cbv zeta in Z.
 rewrite !andb_true_iff in Z. destruct Z as [[[[[[[[D _] _] _] _] _] [[[G _] _] _]] _] _].
 unfold NpcDeepLdEval.wiretest in G. apply drive_ok in G,D,D0,D1,D2,D3,S.
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ G)) as X. rewrite A in X.
 pose proof (tap_bit _ _ H _ _ _ (width_ok _ _ _ W)) as Y. rewrite <- Cause in C. rewrite C in Y.
 pose proof (proj1 (forallb_forall _ _) PipelineLoadWakeCapture.cert (Z.to_nat q) ltac:(apply in_seq;lia)) as V0.
 unfold PipelineLoadWakeCapture.test in V0. rewrite Z2Nat.id in V0 by lia. cbv zeta in V0.
 pose proof (width_ok _ _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ V0))))) as We.
 pose proof (PipelineLoadWakeGo.sampled d st H _ 32 We ltac:(lia)) as K.
 rewrite Ew,T in K.
 unfold NpcDeepLdIqLsuBank.val.
 rewrite (PipelineLoadFallback.pass _ _ H U _ 32 _ _ _ ltac:(lia) V D0 (width_of _ _ _ S) X),
  (ExLoadResponse.conditional _ _ H _ 32 _ _ _ true _ _ ltac:(lia) S Y
    (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ D1)) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ D))),
  (PipelineLoadFallback.pass _ _ H U _ 32 _ _ _ ltac:(lia) I1 D1 (width_of _ _ _ D2) X),
  (PipelineLoadFallback.pass _ _ H U _ 32 _ _ _ ltac:(lia) I2 D2 (width_of _ _ _ D3) Y),
  (ExLoadResponse.conditional _ _ H _ 32 _ _ _ true _ _ ltac:(lia) D3 K
   (good_tap _ _ H 32 (t (PipelineLoadWakeCapture.ew_pin q) 43 0) ltac:(lia) ltac:(split;[exact We|cbn [t offset size];lia]))
   (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ D))).
 unfold value. rewrite <-Ew. reflexivity.
Qed.
Lemma position:word st (id (placed (row q)))=PipelineLoadRealign.position (source st q) (word st (LdOwnerRead.ff q 21)).
Proof.
 pose proof pins as V. unfold test in V. cbv zeta in V.
 destruct (andb_prop _ _ V) as [V1 D]. apply drive_ok in D.
 pose proof (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ V1)))))))))))))) as R.
 pose proof (proj1 (forallb_forall _ _) PipelineLoadDevice.verified (Z.to_nat q) ltac:(apply in_seq;lia)) as W.
 unfold PipelineLoadDevice.test in W. rewrite Z2Nat.id in W by lia. cbv zeta in W.
 destruct (andb_prop _ _ (proj1 (andb_prop _ _ W))) as [A P]. apply Z.eqb_eq in A.
 destruct (PhysicalPc.get _ _ H _ _ _ _ (width_ok _ _ _ R)) as [B X].
 pose proof (proj2 (good_tap _ _ H 2 _ ltac:(lia) (proper_ok _ _ _ P))) as Z.
 pose proof (join_value d st 2 3 _ (RV.lit 3 0) _ 0 ltac:(lia) ltac:(lia) Z eq_refl) as Y.
 change (ev d st (amount q)=NativeStore.value 5 (parts (bitSlice (word st (id (va q))) 0 2) 0 2 3)) in Y.
 rewrite A,PipelineLoadRealign.offset in Y.
 set (o:=PipelineLoadRealign.off (word st (LdOwnerRead.ff q 21))) in *.
 assert (O:0<=o<32) by (unfold o,PipelineLoadRealign.off;pose proof (Z.mod_pos_bound (word st (LdOwnerRead.ff q 21)) 4 ltac:(lia));lia).
 pose proof (guard _ _ _ _ Y O) as G.
 apply (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ D)).
 apply (compute _ _ H _ _ _ _ _ _ D).
 unfold ev,RV.resize,RV.cast. unfold ev in G. cbn [evalExpr] in G |- *. rewrite G.
 unfold op,node. cbn [evalExpr]. unfold rd in X. unfold source. rewrite X.
 unfold PipelineLoadRealign.position. fold o.
 change (NativeStore.value 32 (Z.land ((Z.shiftl (word st (id (raw (row q))) mod 2^32) (o mod 2^5) mod 2^32) mod 2^32) (Z.ones 32))=
    NativeStore.value 32 (Z.shiftl (word st (id (raw (row q)))) o mod 2^32)).
 rewrite (Z.mod_small _ _ B),(Z.mod_small o (2^5) O),Z.land_ones by lia.
 rewrite !Z.mod_mod by lia. reflexivity.
Qed.
End Circuit. End PipelineLoadHeldWakeBus.
