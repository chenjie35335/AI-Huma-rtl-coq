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
Module PipelineLoadFwdRaw.
Import PipelineWriteWinner PipelineLoadFwdMux NpcDeepLdKeep.
Lemma chosen init env s h q i:DutTrace.legal init env s (S h) -> 0<=q<64 ->
 PipelineLoadUnique.single (fst(s h)) q -> (14<=i<18)%nat ->
 let d:=fst(s(S h)) in PipelineWriteLaunch.wbd d q i -> PipelineLoadGroup.wbd d q.
Proof.
 intros M Q One I d W.
 destruct (Frame.at_edge _ _ _ _ M) as [g H].
 destruct (PipelineWriteWinner.chosen g d q H i I W) as [T C].
 assert (Z:forall l,(i<=l<18)%nat -> action d q l=1).
 { induction l as [|l IH];intro J;[lia|].
   rewrite (mux g d q H Q (S l) ltac:(lia)).
   destruct (Nat.eq_dec i (S l)) as [->|N];[now rewrite T|].
   destruct (target d q (S l)) eqn:B.
   - unfold target in T,B. rewrite andb_true_iff,Z.eqb_eq in T,B.
     exfalso. apply (PipelineLoadUnique.unique _ _ _ _ _ M One i I (proj1 T) (proj2 T)).
     exists (S l). split;[lia|]. split;[lia|]. split;[exact (proj1 B)|]. exact (eq_trans (proj2 B) (eq_sym (proj2 T))).
   - destruct (Nat.eqb_spec (S l) 14);[lia|]. replace (S l-1)%nat with l by lia. apply IH;lia. }
 split.
 - rewrite <- (proj1 (PipelineWriteMixed.aligned _ Q)). exact (proj2 (proj2 W)).
 - specialize (Z 17%nat ltac:(lia)). unfold action in Z.
   rewrite (proj1 (PipelineWritePriority.wires q 17 Q ltac:(lia))) in Z. exact Z.
Qed.
Lemma state_of a d q i:observed a d -> 0<=q<64 -> PipelineWriteLaunch.wbd d q i ->
 state d q=2 \/ state d q=3.
Proof.
 intros H Q [_ [_ B]]. destruct (Z.eq_dec (state d q) 2);[auto|]. destruct (Z.eq_dec (state d q) 3);[auto|].
 rewrite (proj1 (PipelineLoadNoTakeCache.quiet _ _ _ H Q n n0)) in B. discriminate.
Qed.
Lemma prior_of a d q i:observed a d -> routed a d -> 0<=q<64 ->
 PipelineWriteLaunch.wbd d q i -> PipelineLoadGroup.wbd d q -> prior d q.
Proof.
 intros H U Q W G. split.
 - destruct (PipelineLoadWordMux.device d q) eqn:D;[|reflexivity].
   pose proof (PipelineLoadDevicePort.active _ _ _ H Q D).
   pose proof (state_of _ _ _ _ H Q W). lia.
 - split;[|exact (PipelineLoadNoTakeWake.idle _ _ _ H Q (PipelineLoadFwdState.idle _ _ _ H U Q G))].
   unfold PipelineLoadWordMux.cached,PipelineWriteDc.returned.
   destruct (flag d (id (PipelineOverlap.lane q 1%nat))) eqn:Y;[|reflexivity].
   pose proof (PipelineOverlap.overlap _ _ H U _ Q (proj1 G) Y) as O. discriminate (eq_trans (eq_sym (proj2 G)) O).
Qed.
Theorem trace init env s h q i:
 DutTrace.legal init env s (S(S h)) -> StqFastTypeQNoA.rv32im s (S(S h)) -> 0<=q<64 ->
 PipelineLoadUnique.single (fst(s h)) q -> (14<=i<18)%nat ->
 let d:=fst(s(S h)) in let e:=fst(s(S(S h))) in state e q=9 ->
 PipelineWriteLaunch.wbd d q i -> word d (NpcDeepLdIqLsuHasData.status i)<>2 ->
 ExLoadAgUpdate.accepted d q=false /\
 PipelineLoadPhysicalData.raw e q=PipelineLoadRealign.position (word d (id (PipelineLoadFwdPlace.src i))) (word d (LdOwnerRead.ff q 21)).
Proof.
 intros L N Q One I d e V W Good.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (ExLoadMux.frame _ _ _ _ P) as [a [H U]].
 split.
 - destruct (ExLoadAgUpdate.accepted d q) eqn:T;[|reflexivity].
   pose proof (state_of a d q i H Q W) as S0.
   pose proof (StqFastTypeQNoA.plain _ _ _ _ L N) as NA.
   pose proof (NpcDeepLdArrival.prior _ _ _ _ _ P Q ltac:(lia) T) as F.
   pose proof (NpcDeepLdArrival.launch _ _ _ _ L (proj1 (NpcDeepLdIqLsuSpan.launches _ _ _ _ L NA)) (S h) ltac:(lia) _ Q F) as Y.
   pose proof (NpcDeepLdArmed.armed _ _ _ _ _ P Q Y) as S1. fold d in S1. lia.
 - destruct (source a d H U q i Q I (prior_of a d q i H U Q W (chosen _ _ _ _ _ _ P Q One I W))
      (PipelineLoadFwdWinner.unique _ _ _ _ _ _ P Q One I W Good)) as [T R].
   pose proof (PipelineLoadNoTake.inactive _ _ _ _ _ L Q V) as F.
   destruct (Frame.at_edge _ _ _ _ L) as [g H0].
   pose proof (proj1 (PipelineLoadTake.inactive _ _ _ H0 Q F)) as D.
   pose proof (PipelineLoadFallback.read _ _ _ _ _ L Q F T (PipelineLoadErase.retained _ _ _ _ _ L N Q ltac:(unfold e in V;lia))) as Z.
   rewrite (PipelineLoadWordMux.select _ _ _ H0 Q),D in Z. fold d e in Z.
   rewrite <- R. unfold PipelineLoadPhysicalData.raw. destruct (PipelineLoadWordMux.cached e q);exact Z.
Qed.
End PipelineLoadFwdRaw.
