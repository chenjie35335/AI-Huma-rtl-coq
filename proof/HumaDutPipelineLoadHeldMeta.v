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
Module PipelineLoadHeldMeta.
Import NpcDeepLdKeep NpcDeepLdIqLsuDataGate PipelineLoadHeldWindow.
Definition settled d q:=ordinary d q \/ PipelineLoadWordMux.cached d q=true.
Lemma exclusive init env s p q:DutTrace.legal init env s (S p) ->
 StqFastTypeQNoA.rv32im s (S p) -> (0<p)%nat -> 0<=q<64 ->
 settled (fst(s p)) q ->
 PipelineLoadPaSelect.hit (fst(s p)) q=false.
Proof.
 intros M Range Pos Q C.
 destruct (PipelineLoadPaSelect.hit _ _) eqn:Hit;[|reflexivity].
 pose proof (DutEdge.previous _ _ _ _ M) as Prev.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ M Range) as NA.
 destruct (Frame.at_edge _ _ _ _ Prev) as [d H].
 destruct (PipelineLoadPaWire.at_port _ _ _ H Q Hit) as (l&[I [T _]]&_).
 destruct (PipelineLoadPaSource.source _ _ _ _ H I T) as (u&U&Active&_&Row&_).
 destruct (lt_dec u 4) as [G|G].
 - destruct (PipelineL1Unique.agu _ _ G Active) as [Ag Eq].
   pose proof (PipelineAgState.fresh _ _ _ _ _ M NA Pos G Ag) as Fresh.
   destruct C as [C|C];[unfold ordinary in C;rewrite Row,Eq in C;lia|].
   pose proof (PipelineLoadNoTakeCache.source _ _ _ H Q C) as State.
   rewrite Row,Eq in State. lia.
 - destruct (PipelineL1Unique.rp _ u ltac:(lia) Active) as [Rp Eq].
   pose proof (proj1 (PipelineRpUnique.replay _ _ (u-4)%nat H ltac:(lia) Rp)) as Res.
   pose proof (proj1 (NpcDeepLdIqRpResident.maintained _ _ _ _ Prev
       ltac:(intros a b B;apply NA;lia) Pos) (u-4)%nat ltac:(lia) Res) as Live.
   change (NpcDeepLdIqRpLive.live (fst(s p)) (PipelineL1Unique.at_rp (fst(s p)) (u-4)%nat)) in Live.
   rewrite <-Eq,<-Row in Live. destruct Live as [_ [State Vacant]].
   destruct C as [C|C];[unfold ordinary in C;lia|].
   rewrite (proj2 (PipelineLoadNoTakeCache.quiet_or_vacant _ _ _ H Q (or_intror Vacant) ltac:(lia))) in C.
   discriminate.
Qed.
Lemma accepted init env s p q:DutTrace.legal init env s (S p) ->
 StqFastTypeQNoA.rv32im s (S p) -> (0<p)%nat -> 0<=q<64 ->
 1<state (fst(s p)) q -> ExLoadAgUpdate.accepted (fst(s p)) q=false.
Proof.
 intros L N J Q C. destruct (ExLoadAgUpdate.accepted _ _) eqn:T;[|reflexivity].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ L N) as NA.
 pose proof (NpcDeepLdArrival.prior _ _ _ _ _ P Q J T) as F.
 pose proof (NpcDeepLdArrival.launch _ _ _ _ L (proj1 (NpcDeepLdIqLsuSpan.launches _ _ _ _ L NA)) p ltac:(lia) _ Q F) as Y.
 pose proof (NpcDeepLdArmed.armed _ _ _ _ _ P Q Y). lia.
Qed.
Definition meta d q:=(ExLoadAgUpdate.stored d q, PipelineLoadPaVa.current d q, PipelineLoadPaStep.result d q).
Lemma advance init env s p q:DutTrace.legal init env s (S p) ->
 StqFastTypeQNoA.rv32im s (S p) -> (0<p)%nat -> 0<=q<64 ->
 settled (fst(s p)) q -> ordinary (fst(s(S p))) q ->
 meta (fst(s(S p))) q=meta (fst(s p)) q.
Proof.
 intros L N P Q D E.
 pose proof (NpcDeepLdIqLsuBack.fresh _ _ _ _ _ L (StqFastTypeQNoA.plain _ _ _ _ L N) Q (sent _ _ E)) as A.
 pose proof (exclusive _ _ _ _ _ L N P Q D) as X.
 assert (B:1<state (fst(s p)) q).
 { destruct D as [D|D];[unfold ordinary in D;lia|].
   destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [a H].
   pose proof (PipelineLoadNoTakeCache.source _ _ _ H Q D). lia. }
 pose proof (accepted _ _ _ _ _ L N P Q B) as R.
 unfold meta,ExLoadAgUpdate.stored.
 rewrite (PipelineLoadPaHistory.stable _ _ _ _ _ L Q),(PipelineLoadPaVa.update _ _ _ _ _ L Q A),
  (ExLoadAgUpdate.on_trace _ _ _ _ _ L Q),A,X,R. unfold ExLoadAgUpdate.stored. now rewrite Zmod_mod.
Qed.
Lemma held init env s k t q:DutTrace.legal init env s k ->
 StqFastTypeQNoA.rv32im s k -> 0<=q<64 -> origin s q t k -> settled (fst(s t)) q ->
 meta (fst(s k)) q=meta (fst(s t)) q.
Proof.
 induction k as [|p IH];[intros _ _ _ [T _];lia|].
 intros L N Q [T [B V]] X.
 destruct (Nat.eq_dec t p) as [->|D];[exact (advance _ _ _ _ _ L N ltac:(lia) Q X (V (S p) ltac:(lia)))|].
 rewrite (advance _ _ _ _ _ L N ltac:(lia) Q (or_introl (V p ltac:(lia))) (V (S p) ltac:(lia))).
 refine (IH (DutEdge.previous _ _ _ _ L) ltac:(intros a b S0;apply N;lia) Q _ X).
 split;[lia|]. split;[exact B|]. intros u U. apply V;lia.
Qed.
End PipelineLoadHeldMeta.
