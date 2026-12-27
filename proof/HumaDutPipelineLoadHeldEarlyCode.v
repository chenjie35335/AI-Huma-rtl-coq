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
From Huma Require Import HumaDutPipelineLoadFwdFn HumaDutLdOwnerUpdate.
From Huma Require Import HumaDutPipelineLoadPending HumaDutPipelineLoadFwdCode HumaDutPipelineLoadHeldWakeFinal.
From Huma Require Import HumaDutNpcDeepLdAg HumaDutNpcDeepLdWindow HumaDutNpcDeepLdIqLsuBack.
Module PipelineLoadHeldEarlyCode.
Import NpcDeepLdIqLsuStage PipelineL1Slots PipelineL1Rank PipelineLoadFwdFn.
Lemma from_target init env s j i q:DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 PipelineWriteWinner.target (fst(s(S j))) q i=true ->
 let st:=fst(s j) in exists u, PipelineLoadUnique.origin st q u /\ PipelineLoadDirect.fn (fst(s(S j))) i=value st u.
Proof.
 intros L I T st. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (Frame.at_edge _ _ _ _ L) as [g Obs].
 unfold PipelineWriteWinner.target in T. rewrite andb_true_iff,Z.eqb_eq in T. destruct T as [A Eq0].
 rewrite (NpcDeepLdIqLsuPairs.live _ _ _ _ _ L I) in A. apply andb_true_iff in A as [V _]. apply Z.eqb_eq in V.
 destruct (pins i I) as (Y&W&Expr&Live&Addr).
 pose proof (proj2 (PipelineL1Bus.eval d st (tree i) H Y)) as D. rewrite W,Expr in D.
 destruct (NpcDeepLdIqLsuStage.verified i I) as (_&_&_&_&[At _]&_).
 pose proof (ExLoadMux.write d st H (src (line1 i)) 86 _ At D) as Eq.
 change (StqWrite.cut (word st (id (src (line1 i)))) 85 1=1) in V.
 rewrite Eq, (PipelineL1Bus.slice d st (tree i) 85 1 _ H Y ltac:(lia) ltac:(lia) ltac:(lia) Live) in V.
 destruct (PipelineLoadPaSource.witness st (gs i) V) as (u&U&F&M).
 assert (Len:List.length (gs i)=8%nat).
 { assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;reflexivity. }
 rewrite Len in U,F. destruct (slot _ _ _ u H I U F) as [G R].
 exists u. split.
 - split;[exact U|]. split;[exact G|].
   rewrite <-Eq0.
   unfold NpcDeepLdIqLsuPairs.address. rewrite (proj1 (registers _ _ _ _ _ L I)). symmetry.
   change (StqWrite.cut (word st (id (src (line1 i)))) 77 6=word st (packet u)).
   rewrite Eq. exact (eq_trans (PipelineL1Bus.slice d st (tree i) 77 6 _ H Y ltac:(lia) ltac:(lia)
    ltac:(lia) Addr) (M _)).
 - destruct (PipelineLoadDirect.cert _ I) as (_&_&_&_&Cap&_).
   destruct (DutEdge.at_edge _ _ _ _ L) as [b [P Z]].
   pose proof (Capture.capture _ _ _ P Z _ _ _ Cap) as C.
   change (PipelineLoadDirect.fn (fst(s(S j))) i=StqWrite.cut (word st (id (src (line1 i)))) 42 3) in C.
   rewrite C,Eq. exact (eq_trans (PipelineL1Bus.slice d st (tree i) 42 3 _ H Y ltac:(lia) ltac:(lia)
    ltac:(lia) (path _ I)) (M _)).
Qed.
Import PipelineL1Unique PipelineLoadFwdCode.
Lemma field init env s h q i:
 DutTrace.legal init env s (S h) -> 0<=q<64 ->
 PipelineLoadUnique.single (fst(s h)) q -> (14<=i<18)%nat ->
 LdOwnerUpdate.allocated (fst(s h)) q=false ->
 PipelineWriteWinner.target (fst(s(S h))) q i=true ->
 PipelineLoadDirect.fn (fst(s(S h))) i=ExLoadAgUpdate.stored (fst(s(S h))) q.
Proof.
 intros M Q One I Alloc W.
 destruct (from_target _ _ _ _ _ _ M I W) as (u&O&F).
 pose proof (DutEdge.previous _ _ _ _ M) as L.
 destruct (ExLoadMux.frame _ _ _ _ L) as (d&H&U).
 destruct (Frame.at_edge _ _ _ _ M) as [a P].
 assert (Bound:0<=PipelineLoadDirect.fn (fst(s(S h))) i<8).
 { destruct (PipelineLoadDirect.cert _ I) as (_&Width&_).
   pose proof (proj1 (proj1 (proj1 (PipelineLoadExpand.ports _ I)))) as I0.
   unfold PipelineLoadShifted.low in I0. rewrite Width in I0. exact (proj1 (PhysicalPc.get _ _ P _ _ _ _ I0)). }
 unfold ExLoadAgUpdate.stored. rewrite (ExLoadAgUpdate.on_trace _ _ _ _ _ M Q),Alloc.
 rewrite <- (Z.mod_small _ _ Bound) at 1. rewrite F. f_equal.
 destruct (ExLoadAgUpdate.accepted (fst(s h)) q) eqn:A.
 - destruct (PipelineLoadFwdCode.origin _ _ _ H Q A) as (l&J&X&B). rewrite (One u l O X).
   unfold PipelineLoadFwdFn.value. rewrite (proj2 (Nat.ltb_lt _ _) J).
   rewrite (proj2 (ExLoadAgSelect.on_trace _ _ _ _ _ L Q A)). exact (eq_sym B).
 - destruct O as [J [G E]].
   destruct (lt_dec u 4) as [R|R].
   + destruct (agu _ _ R G) as [Ag Eq]. rewrite Eq in E.
     rewrite (PipelineLoadPaForward.to_hit _ _ H q u R Ag E) in A. discriminate.
   + exact (PipelineLoadFwdFn.replay _ _ _ u H U Q ltac:(lia) E).
Qed.
Lemma automatic init env s t q i:DutTrace.legal init env s t ->
 StqFastTypeQNoA.rv32im s t -> (0<t)%nat -> 0<=q<64 ->
 NpcDeepLdAg.sent (fst(s t)) q=true -> (14<=i<18)%nat -> PipelineWriteWinner.target (fst(s t)) q i=true ->
 PipelineLoadDirect.fn (fst(s t)) i=ExLoadAgUpdate.stored (fst(s t)) q.
Proof.
 intros M N P Q Sent I W. destruct t as [|h];[lia|].
 pose proof (proj1 (NpcDeepLdWindow.powered _ _ _ _ _ M Q (proj1 (andb_prop _ _ Sent)))) as J.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ M N) as NA.
 exact (field _ _ _ _ _ _ M Q (PipelineLoadPending.exclusive _ _ _ _ M NA h q ltac:(lia)) I
  (NpcDeepLdIqLsuBack.fresh _ _ _ _ _ M NA Q Sent) W).
Qed.
End PipelineLoadHeldEarlyCode.
