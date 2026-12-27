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
From Huma Require Import HumaDutLoadCore HumaDutGuard HumaDutPipelineLoadPfEdge HumaDutPipelineLoadPfFold HumaDutRobFlags HumaDutSqNextFields HumaDutRobDoneCursor HumaDutRobDonePort HumaDutSqNextEntries HumaDutWbRobRest HumaDutDest HumaDutExLoadTimeline HumaDutWbRobEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutNpcDeepLifeWait HumaDutFrontRetired HumaDutNpcDeepTagUnited HumaDutWbRobGeneration HumaDutWbRobLoadExpect HumaDutCsrPathCompletion HumaDutStqFastTypeReplay HumaDutStqFastTypeNormal HumaDutStqFastTypeEval HumaDutStqFastTypeLink HumaDutLdOwnerOrigin HumaDutWbRobEnqueue HumaDutMatchDispatch HumaDutCapture HumaDutRobDoneHistory HumaDutWbRobTransition.
From Huma Require Import HumaDutPipelineLoadPfDemand HumaDutPipelineLoadPfExclusive HumaDutPipelineLoadPfClear HumaDutPipelineLoadPfClaim HumaDutNpcDeepLdIqSc HumaDutNpcDeepPartSource HumaDutWbRobCommit.
From Huma Require Import HumaDutPipelineLoadHeld HumaDutPrf HumaDutPipelineWriteConflict
 HumaDutStateNextProducer HumaDutExLoadReplay HumaDutWbRobEdge HumaDutWbRobTransition.
From Huma Require Import HumaDutLoadCore HumaDutRobDoneRecovery.
From Huma Require Import HumaDutPipelineLoadReplay HumaDutPipelineLoadChannel HumaDutPipelineLoadPf
 HumaDutPipelineLoadAgReady HumaDutNpcDeepLdResponse HumaDutNpcDeepLdKeep HumaDutNpcDeepLdState
 HumaDutNpcDeepLdAg HumaDutNpcDeepLdIqAgAge HumaDutWbRobHistory HumaDutCsrPathIqLoadTag
 HumaDutCsrPathIqLoadSelect HumaDutCsrPathIqLoadPropagate HumaDutNpcDeepLdIqAgDest HumaDutExLoadQueue.
From Huma Require Import HumaDutExLoadTree HumaDutExLoadPaths HumaDutExLoadFinal HumaDutExLoadMux HumaDutReadZero.
From Huma Require Import HumaDutPipelineLoadReturn HumaDutPipelineLoadTag HumaDutPipelineLoadGuard.
From Huma Require Import HumaDutPipelineLoadIssued HumaDutPipelineLoadHeld HumaDutPipelineLoadConsensus
 HumaDutNpcDeepLdIqLsuConsistent HumaDutNpcDeepLdIqLsuClean HumaDutNpcDeepLdIqLsuWbp
 HumaDutNpcDeepLdIqLsuMux HumaDutNpcDeepLdIqLsuStable HumaDutArbResults HumaDutExLoadBank.
From Huma Require Import 
 HumaDutPipelineLoadPrfMux HumaDutPipelineLoadRsIndex HumaDutPipelineOperandGrant 
 HumaDutPipelineRegisterVersion HumaDutPipelineLoadAgRoute HumaDutPipelineLoadChecker 
 HumaDutFrontTranslation HumaDutPipelineLoadChosen HumaDutChecker 
 HumaDutPipelineLoadOperand HumaDutPipelineLoadPaCertain HumaDutNpcDeepLdIqLsuFault 
 HumaDutPipelineLoadBusyLaunch HumaDutNpcDeepStaTlbBusyEffective HumaDutPipelineStoreBoth 
 HumaDutPipelineLoadAgDecode HumaDutCsrPathIqRs1 HumaDutPc 
 HumaDutPipelineLoadReturned HumaDutPipelineDelivery HumaDutPipelineStoreWindow 
 HumaDutStqStaMode HumaDutNpcDeepStaTlbStable HumaDutPipelineLoadWrite 
 HumaDutCsrEvent HumaDutPipelineLoadWindow HumaDutPipelineLoadPfFinal 
 HumaDutPipelineLoadRetired HumaDutPipelineLoadWord HumaDutExLoadAgFinal 
 HumaDutExLoadAgUpdate HumaDutPipelineLoadPaVa HumaDutPipelineLoadMatch 
 HumaDutPipelineLoadReply HumaDutPipelineLoadBus HumaDutNpcDeepLdWindow 
 HumaDutNpcDeepLdIssue HumaDutNpcDeepLdDistinct HumaDutCsrPathIqLoadPending 
 HumaDutPipelineLoadEqual HumaDutPipelineLoadSaved HumaDutPipelineLoadDevicePort 
 HumaDutPipelineLoadDevice HumaDutPipelineLoadForward HumaDutPipelineLoadWordMux 
 HumaDutPipelineLoadRealign HumaDutPipelineLoadExtract HumaDutNpcDeepLdIqLsuResult 
 HumaDutCsrPathIqLoadResult HumaDutNpcDeepLdIqLsuBack HumaDutPipelineLoadFormat 
 HumaDutPipelineLoadWordPins HumaDutPipelineLoadHazard HumaDutPipelineStoreResidency 
 HumaDutPipelineLoadPhysicalData HumaDutPipelineStoreReport HumaDutStqProtocol 
 HumaDutPipelineStoreChecker HumaDutPipelineSv32Load HumaDutPipelineFetchReport 
 HumaDutPipelineWalk HumaDutPipelineDirect HumaDutPtwNextLineRecords 
 HumaDutFaultData HumaDutKnownMismatch HumaDutCsrPathExact 
 HumaDutPipelineLoadGuarded HumaDutPipelineMemoryChecker HumaDutPipelineEpochScan 
 HumaDutPipelinePulseCheck HumaDutPipelinePulseRetire HumaDutPipelineWakeFind 
 HumaDutPipelineEpochService HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge 
 HumaDutPipelinePulseEvidence HumaDutPipelinePulseFinal HumaDutPipelinePulseLoad 
 HumaDutArbReplay HumaDutStqFastHistory HumaDutPipelineLoadNormal 
 HumaDutPipelineTranslated HumaDutPipelineRetirement HumaDutPipelineConsumer 
 HumaDutPipelineLoadNormalSingle HumaDutPipelinePeripheral.
From Huma Require Import HumaDutLdEnable HumaDutCsrIrq HumaDutPipelineLoadFlushPorts HumaDutPipelineLoadFieldReference HumaDutPipelineLoadFieldMapped HumaDutPipelineLoadPfDemand HumaDutPipelineLoadPf HumaDutPipelinePulseFinal HumaDutPipelineLoadPfFinal.
From Huma Require Import HumaDutPipelineLoadFlushIssued HumaDutPipelineLoadBoundary HumaDutPipelineLoadReply HumaDutPipelineLoadFormat.
From Huma Require Import HumaDutPipelineLoadTwin HumaDutPipelineLoadPending
 HumaDutPipelineLoadUnique HumaDutNpcDeepLdIqLsuTlCheck HumaDutNpcDeepLdIqLsuPick
 HumaDutNpcDeepLdIqLsuPriority HumaDutExLoadQueue HumaDutPipelineWriteConflict
 HumaDutNpcDeepLdIqLsuClean HumaDutNpcDeepLdAg HumaDutArbResults.
From Huma Require Import HumaDutPipelineLoadBits HumaDutPipelineIntegerReplay.
Module PipelineIntegerWbPorts.
Import WbRobRetained PipelineLoadBits PipelineIntegerReplay.
Lemma exact_ports init env s limit k n a z q:
 DutTrace.legal init env s limit -> StqFastTypeQPlain.no_atomic s limit -> (k<limit)%nat ->
 let data:=fst(s k) in
 StateNextProducer.mem_result data n a z -> a<>0 -> 0<=q<64 ->
 NpcDeepLdAg.sent data q=true -> LdOwnerRead.index data q=Z.of_nat n ->
 NpcDeepLdKeep.state data q=9 ->
 forall y,In y (ArbResults.results data a) <-> In y (responses data q).
Proof.
 intros L NA Time data M A Q Sent Idx B y.
 pose proof (prefix _ _ _ _ k L ltac:(lia)) as J.
 pose proof (proj1 (CsrPathIqLoadResult.selected _ _ _ _ k n a z L NA ltac:(lia) M)) as Pos.
 pose proof (proj1 (NpcDeepLdIqLsuClean.recover _ _ _ _ k n a z q L NA ltac:(lia) M Q (proj1 (andb_prop _ _ Sent)) Idx)) as F.
 assert (Taken:forall r,In r (NpcDeepLdIqLsuPriority.inputs data q) -> ExLoadQueue.take data r=true).
 { intros r W. unfold data in *. apply filter_In in W as [I D].
   destruct (NpcDeepLdIqLsuBack.before _ _ _ _ _ J ltac:(intros v u H;apply NA;lia) Pos Q Sent B F) as [h [Eq Y]].
   subst k.
   pose proof (PipelineLoadPending.prior _ _ _ _ L h _ ltac:(lia) Q Sent B) as P.
   exact (NpcDeepLdIqLsuTlCheck.clean _ _ _ _ _ _ J Q I D Y
     (PipelineLoadUnique.unique _ _ _ _ _ (DutEdge.previous _ _ _ _ J)
      (PipelineLoadPending.exclusive _ _ _ _ L NA h _ ltac:(lia)))). }
 unfold responses. rewrite in_map_iff. split.
 - intro InY. destruct (StateNextProducer.origin _ _ _ _ a y J A InY) as [m H].
   pose proof (prefix _ _ _ _ (S k) L ltac:(lia)) as J1.
   assert (N1:StqFastTypeQPlain.no_atomic s (S k)) by (intros u w R;apply NA;lia).
   destruct (PipelineWriteConflict.same _ _ _ _ a n m z y J1 N1 A (or_intror M) H).
   destruct H as [H|H].
   + exfalso. exact (PipelineWriteConflict.distinct _ _ _ _ _ _ _ _ _ J1 N1 H M).
   + destruct (NpcDeepLdIqLsuClean.recover _ _ _ _ k n a y q L NA ltac:(lia) H Q (proj1 (andb_prop _ _ Sent)) Idx) as [_ Lane].
     destruct (Frame.at_edge _ _ _ _ J) as [d Obs].
     destruct (NpcDeepLdIqLsuPick.source _ _ _ _ Obs Lane B) as (r&I&F0&Addr&Val).
     assert (W:In r (NpcDeepLdIqLsuPriority.inputs data q)).
     { apply filter_In. split;[exact I|]. unfold NpcDeepLdIqLsuPriority.matches. fold data in F0,Addr. rewrite F0,Addr,Z.eqb_refl. reflexivity. }
     exists r. split;[|exact W]. fold data in Val. unfold ExLoadQueue.response in Val. rewrite (Taken _ W) in Val. exact (eq_sym Val).
 - intros (r&<-&R). unfold data. rewrite (ExLoadReplay.replace_results _ _ _ _ _ J).
   apply (NpcDeepLdIqLsuStable.present _ _ n _).
   exact (PipelineLoadTwin.replicate _ _ _ _ _ _ _ _ J
      (PipelineLoadTwin.recover_packet _ _ _ _ k n a z q L NA ltac:(lia) M Q (proj1 (andb_prop _ _ Sent)) Idx)
      R (Taken _ R)).
Qed.
End PipelineIntegerWbPorts.
