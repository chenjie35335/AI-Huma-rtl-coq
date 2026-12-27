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
Module PipelineLoadHeldStep.
Import NpcDeepLdKeep NpcDeepLdIqLsuDataGate PipelineLoadRawBypass PipelineLoadNoTakePort.
Lemma closed d st q:observed d st -> routed d st -> 0<=q<64 -> ordinary st q ->
 flag st (PipelineWriteRows.bank false q)=false /\ PipelineLoadWordMux.cached st q=false /\
 flag st (id (NpcDeepLdGate.parked (NpcDeepLdGate.route q)))=false.
Proof.
 intros H U Q V. unfold ordinary in V.
 destruct (PipelineLoadNoTakeCache.quiet _ _ _ H Q ltac:(lia) ltac:(lia)) as [B C].
 split;[exact B|]. split;[exact C|].
 pose proof (proj2 (proj2 (control d st q H U Q (or_introl V)))) as P.
 pose proof (NpcDeepLdWires.verified _ Q) as Z. unfold NpcDeepLdWires.check in Z.
 destruct (andb_prop _ _ Z) as [Za _]. destruct (andb_prop _ _ Za) as [Zaa _]. destruct (andb_prop _ _ Zaa) as [_ Zb]. destruct (andb_prop _ _ Zb) as [Zc _]. destruct (andb_prop _ _ Zc) as [Zd _]. destruct (andb_prop _ _ Zd) as [_ Ze].
 assert (E:id (NpcDeepLdWires.wires q 56%nat)=id (NpcDeepLdGate.parked (NpcDeepLdGate.route q))).
 { apply Z.eqb_eq. exact Ze. }
 rewrite <-E. exact (NpcDeepLdEval.off_value _ _ _ P).
Qed.
Theorem inactive init env s k q:DutTrace.legal init env s k -> 0<=q<64 ->
 ordinary (fst(s k)) q -> PipelineLoadSample.taking (fst(s k)) q=false.
Proof.
 intros L Q V. destruct (ExLoadMux.frame _ _ _ _ L) as [d [H U]].
 set (st:=fst(s k)) in *.
 destruct (closed _ _ _ H U Q V) as [Bank [Cache Park]].
 pose proof (PipelineLoadNoTakeWake.idle _ _ _ H Q Park) as Rp.
 destruct (PipelineLoadTake.controls _ _ _ H Q) as [Mm Rs].
 assert (Device:PipelineLoadWordMux.device st q=false).
 { destruct (PipelineLoadWordMux.device st q) eqn:B;[|reflexivity].
   pose proof (PipelineLoadDevicePort.active _ _ _ H Q B). unfold ordinary in V. lia. }
 pose proof (proj1 (forallb_forall _ _) PipelineLoadRawBypass.checked (Z.to_nat q) ltac:(apply in_seq;lia)) as X.
 unfold PipelineLoadRawBypass.test in X. rewrite Z2Nat.id in X by lia. cbv zeta in X.
 rewrite !andb_true_iff in X. destruct X as [[[[[[[[A B0] C] D] E] G] J] Y] _].
 apply Z.eqb_eq in Y. unfold PipelineLoadSample.taking. rewrite <-Y.
 pose proof (fun i=>disabled _ _ H q i Q Bank) as Z.
 pose proof (outer _ _ H U _ _ _ J (Z 14%nat ltac:(lia)) I) as a.
 pose proof (outer _ _ H U _ _ _ G (Z 15%nat ltac:(lia)) a) as b.
 pose proof (outer _ _ H U _ _ _ E (Z 16%nat ltac:(lia)) b) as c.
 pose proof (outer _ _ H U _ _ _ D (Z 17%nat ltac:(lia)) c) as e.
 pose proof (bypass _ _ H _ _ _ C Rp e) as f.
 pose proof (bypass _ _ H _ _ _ B0 (eq_trans Rs Cache) f) as g.
 exact (bypass _ _ H _ _ _ A (eq_trans Mm Device) g).
Qed.
Definition pair st q:=(NpcDeepLdIqLsuResult.value st q,PipelineLoadPhysicalData.raw st q).
Lemma observer init env s t q:DutTrace.legal init env s t -> 0<=q<64 ->
 let d:=fst(s t) in ordinary d q ->
 PipelineLoadPhysicalData.raw d q=PipelineLoadSample.retained d q.
Proof.
 intros L Q d V. destruct (ExLoadMux.frame _ _ _ _ L) as (a&H&U).
 pose proof (inactive _ _ _ _ _ L Q V) as T.
 pose proof (PipelineLoadFallback.fallback _ _ H U _ Q T) as Eq.
 rewrite (PipelineLoadWordMux.select _ _ _ H Q),(proj1 (PipelineLoadTake.inactive _ _ _ H Q T)) in Eq.
 unfold PipelineLoadPhysicalData.raw,d. destruct (PipelineLoadWordMux.cached (fst(s t)) q);exact Eq.
Qed.
Lemma step init env s p q:DutTrace.legal init env s (S p) ->
 StqFastTypeQNoA.rv32im s (S p) -> 0<=q<64 ->
 let d:=fst(s p) in let e:=fst(s(S p)) in ordinary e q -> NpcDeepLdIqLsuFault.failed e q=false ->
 ordinary d q -> pair e q=pair d q /\ NpcDeepLdIqLsuFault.failed d q=false.
Proof.
 intros L N Q d e V F B.
 assert (G:PipelineLoadEntry.buffered e q) by (unfold ordinary in V;unfold PipelineLoadEntry.buffered;tauto).
 pose proof (NpcDeepLdIqLsuBack.fresh _ _ _ _ _ L (StqFastTypeQNoA.plain _ _ _ _ L N) Q
   (PipelineLoadEntryPf.sent_group _ _ G)) as A.
 split;[|exact (proj1 (NpcDeepLdIqLsuFault.step _ _ _ _ _ L Q A F))].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (ExLoadMux.frame _ _ _ _ P) as (a&H&U).
 pose proof (NpcDeepLdIqLsuCapture.capture _ _ _ _ _ L Q A F (or_introl B)) as C.
 unfold NpcDeepLdIqLsuCapture.stored in C.
 rewrite (NpcDeepLdIqLsuWbp.direct _ _ _ H Q ltac:(unfold ordinary in B;unfold d in B;lia)),andb_false_r in C.
 rewrite (proj1 (NpcDeepLdIqLsuBank.outputs _ _ _ H U Q (or_introl B)) B) in C.
 unfold pair,d,e. rewrite C,(observer _ _ _ _ _ L Q V),(observer _ _ _ _ _ P Q B),
   (PipelineLoadSample.clock _ _ _ _ _ L Q),(PipelineLoadErase.step _ _ _ _ _ L N Q G),(inactive _ _ _ _ _ P Q B).
 reflexivity.
Qed.
End PipelineLoadHeldStep.
