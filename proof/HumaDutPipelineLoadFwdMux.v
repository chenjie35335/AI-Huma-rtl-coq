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
From Huma Require Import HumaDutPipelineLoadFwdPlace.
Module PipelineLoadFwdMux.
Import PipelineLoadRawBypass PipelineLoadWbd.
Local Notation f:=(ResultCheck.cache PipelineLoadRawBypass.mask).
Definition fire st r:=flag st (id (guard (arm r))) && flag st (id (allow r)).
Definition gate st q i:=fire st (port_at q i).
Definition winner st q i:=gate st q i=true /\ (forall j,(i<j<18)%nat -> gate st q j=false).
Definition prior st q:=PipelineLoadWordMux.device st q=false /\ PipelineLoadWordMux.cached st q=false /\
 flag st (id (guard (rp (path_at q))))=false.
Section Proofs.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Lemma pass b a x:base f b a x=true ->
 word st (id (outp b))=if flag st (id (guard b)) then word st (id (datum b)) else word st (id x).
Proof.
 unfold base. rewrite !andb_true_iff. intros [[[[[G D] W] Y] E] C].
 exact (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) (drive_ok _ _ _ _ C)
  (tap_bit _ _ H _ _ _ (width_ok _ _ _ G))
  (PhysicalPc.get _ _ H _ _ _ _ (width_ok _ _ _ D)) (PhysicalPc.get _ _ H _ _ _ _ (width_ok _ _ _ Y))).
Qed.
Lemma propagate r a x:layout cached f r a x=true ->
 word st (id (outp (arm r)))=if fire st r then word st (id (datum (arm r))) else word st (id x).
Proof.
 unfold layout. cbv zeta. rewrite !andb_true_iff.
 intros [[[[[[[T G] V] _] _] K] _] D].
 apply drive_ok in K,D.
 pose proof (tap_bit _ _ H _ _ _ (width_ok _ _ _ G)) as A.
 pose proof T as TC. unfold base in TC. rewrite !andb_true_iff in TC.
 destruct TC as [[[[[_ _] _] Y] _] N]. apply drive_ok in N.
 rewrite (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) D A
   (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ K)) (PhysicalPc.get _ _ H _ _ _ _ (width_ok _ _ _ Y))).
 unfold fire. destruct (flag st (id (guard (arm r))));[|reflexivity].
 rewrite (PipelineLoadFallback.pass _ _ H U _ 32 _ _ _ ltac:(lia) V K (width_of _ _ _ N) A).
 exact (pass _ _ _ T).
Qed.
Lemma source q i:0<=q<64 -> (14<=i<18)%nat -> prior st q -> winner st q i ->
 PipelineLoadSample.taking st q=true /\ PipelineLoadWordBank.read st q=
 PipelineLoadRealign.position (word st (id (PipelineLoadFwdPlace.src i))) (word st (LdOwnerRead.ff q 21)).
Proof.
 intros Q I [Mm [Rs Rp]] [T B].
 unfold gate,fire in T. apply andb_prop in T as [X Y].
 split.
 - destruct (PipelineLoadSample.taking st q) eqn:A;[reflexivity|].
   rewrite (PipelineLoadWbd.inactive _ _ _ H U Q _ I A X) in Y. discriminate.
 - rewrite <- (PipelineLoadFwdPlace.placed _ _ _ _ H Q I).
   pose proof (proj1 (forallb_forall _ _) PipelineLoadRawBypass.checked (Z.to_nat q) ltac:(apply in_seq;lia)) as W.
   unfold PipelineLoadRawBypass.test in W. rewrite Z2Nat.id in W by lia. cbv zeta in W.
   rewrite !andb_true_iff in W. destruct W as [[[[[[[[A B0] C] D] E] G] J] _] Z].
   apply Z.eqb_eq in Z.
   destruct (PipelineLoadTake.controls _ _ _ H Q) as [Dev Cache].
   rewrite (PipelineLoadWordPins.value _ _ Q),<-Z,(pass _ _ _ A),Dev,Mm,
     (pass _ _ _ B0),Cache,Rs,(pass _ _ _ C),Rp.
   rewrite (propagate _ _ _ D),(propagate _ _ _ E),(propagate _ _ _ G),(propagate _ _ _ J).
   assert (T:gate st q i=true) by (unfold gate,fire;now rewrite X,Y).
   change (fire st (l3 (path_at q))) with (gate st q 17%nat).
   change (fire st (l2 (path_at q))) with (gate st q 16%nat).
   change (fire st (l1 (path_at q))) with (gate st q 15%nat).
   change (fire st (l0 (path_at q))) with (gate st q 14%nat).
   assert (A0:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
   destruct A0 as [->|[->|[->| ->]]];try rewrite (B 17%nat ltac:(lia));try rewrite (B 16%nat ltac:(lia));try rewrite (B 15%nat ltac:(lia));rewrite T;reflexivity.
Qed.
End Proofs.
End PipelineLoadFwdMux.
