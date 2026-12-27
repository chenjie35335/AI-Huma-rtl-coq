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
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutNpcDeepLdAg HumaDutStateNextProducer.
From Huma Require Import HumaDutLdOwnerRead.
From Huma Require Import HumaDutNpcDeepLdIqLsuSpan HumaDutStqFastTypeQPlain HumaDutWbRobRetained
 HumaDutNpcDeepLdDistinct HumaDutCsrPathIqLoadPending HumaDutNpcDeepLdWindow HumaDutNpcDeepLdIssue
 HumaDutNpcDeepTagUnited HumaDutFrontRetired.
From Huma Require Import HumaDutNpcDeepLdIqLsuClean.
From Huma Require Import HumaDutRobDoneHistory HumaDutRobDonePhysical HumaDutPriority HumaDutEdge.
From Huma Require Import HumaDutCsrPathIqFault HumaDutRobDoneSpan.
From Huma Require Import HumaDutNpcDeepLdIqLsuRetire HumaDutNpcDeepLdIqLsuSpan
 HumaDutNpcDeepLdIqLsuStableData HumaDutNpcDeepLdIqLsuPriority HumaDutNpcDeepLdIqLsuWbp
 HumaDutNpcDeepLdIqLsuPick HumaDutNpcDeepLdKeep HumaDutNpcDeepLdIqLsuStable.
From Huma Require Import HumaDutNpcDeepLdIqLsuMux HumaDutNpcDeepLdIqLsuCapture HumaDutExLoadQueue HumaDutNpcDeepLdIqLsuDirect HumaDutNpcDeepLdFree.
From Huma Require Import HumaDutPipelineIntegerWbPorts HumaDutPipelineIntegerWbOwner HumaDutNpcDeepLdIqLsuSticky HumaDutNpcDeepLdIqLsuDirect.
Module PipelineIntegerWbData.
Import PipelineIntegerWbOwner PipelineIntegerReplay NpcDeepLdIqLsuClean NpcDeepLdIqLsuSpan NpcDeepLdIqLsuPriority WbRobRetained NpcDeepLdWindow StateNextProducer.
Lemma uniform init env s h k n a z q value:
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (k<h)%nat ->
 mem_result (fst(s k)) n a z -> a<>0 -> 0<=q<64 -> present s q k=true ->
 LdOwnerRead.index (fst(s k)) q=Z.of_nat n ->
 (forall y,lane (fst(s k)) q y -> y=value) -> merged s k a=value.
Proof.
 intros L NA Time M A Q Sent Idx All.
 pose proof (prefix _ _ _ _ k L ltac:(lia)) as J.
 assert (Every:forall y, In y (ArbResults.results (fst(s k)) a) -> y=value).
 { intros y InY. destruct (StateNextProducer.origin _ _ _ _ a y J A InY) as [m H].
   pose proof (prefix _ _ _ _ (S k) L ltac:(lia)) as J1.
   assert (N1:StqFastTypeQPlain.no_atomic s (S k)) by (intros u w R;apply NA;lia).
   destruct (PipelineWriteConflict.same _ _ _ _ a n m z y J1 N1 A (or_intror M) H).
   destruct H as [H|H].
   + exfalso. exact (PipelineWriteConflict.distinct _ _ _ _ _ _ _ _ _ J1 N1 H M).
   + exact (All y (proj2 (recover _ _ _ _ k n a y q L NA Time H Q Sent Idx))). }
 pose proof (NpcDeepLdIqLsuStable.present _ _ _ _ M) as Z0.
 rewrite <- (ExLoadReplay.replace_results _ _ _ _ a J) in Z0.
 unfold merged. apply Z.bits_inj. intro i.
 destruct (Z.testbit value i) eqn:B.
 - apply PipelineLoadBits.driven. exists z. split;[exact Z0|now rewrite (Every z Z0)].
 - destruct (Z.testbit (fold_right Z.lor 0 (ArbResults.results (fst(s k)) a)) i) eqn:F;[|reflexivity].
   apply PipelineLoadBits.driven in F as (y&Y&W). rewrite (Every y Y),B in W. discriminate.
Qed.
Definition conflict (s:nat->IFF) p u n v q :=
 held s p u q n /\ NpcDeepLdKeep.state (fst(s p)) q=9 /\
 NpcDeepLdKeep.state (fst(s u)) q=6 /\
 exists tail,PipelineLoadBits.responses (fst(s p)) q=merged s u v::tail /\
 merged s p v=Z.lor (merged s u v) (fold_right Z.lor 0 tail) /\
 Z.lor (merged s p v) (merged s u v)=merged s p v /\ tail<>[].
Theorem collision init env s h p u n v z y r :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h ->
 retired env s h p n -> (p<u<h)%nat -> v<>0 -> unallocated s p u n ->
 mem_result (fst(s p)) n v z -> mem_result (fst(s u)) n v y ->
 merged s p v<>merged s u v -> 0<=r<64 -> held s p u r n -> conflict s p u n v r.
Proof.
 intros L N (j&i&a&J&E&W&X&A&T) U NZ G M M' Diff.
 pose proof (prefix _ _ _ _ (S j) L J) as K.
 assert (Nj:StqFastTypeQPlain.no_atomic s (S j)) by (intros t b R;apply N;lia).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ p L ltac:(lia))) as [d H].
 destruct (NpcDeepLdIqLsuStableData.repeated _ _ _ _ p u _ _ _ _ L N U G M M') as
      (q&Q'&Span&Z&Y&Df&F&_&_&_&Result).
 destruct (proj1 Span p ltac:(lia)) as (Pr&Ip&_).
   assert (Uj:(u<j)%nat).
   { destruct (Nat.lt_ge_cases u j);[assumption|].
     destruct (proj1 Span j ltac:(lia)) as (Pj&Tj&_).
     pose proof (CsrPathIqLoadPending.pending _ _ _ _ _ _ K (fun t b R=>Nj t b ltac:(lia)) ltac:(lia) Q' Pj Tj) as [_ [_ NZ0]].
     destruct (RobPhysical.event _ _ _ _ _ K E) as [_ [_ [_ PJ]]].
     destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ K)) as [e HK].
     pose proof (proj1 (CsrPathIqFault.clean _ _ HK i
       (proj1 (proj2 (RobSpan.spec _ _ HK) i) (proj2 (proj2 E))) W)) as Irq.
     exfalso. apply NZ0. rewrite X. exact (proj2 (proj2 (PJ i (Nat.le_refl i))) Irq). }
   destruct (proj1 Span u ltac:(lia)) as (Pu&Tu&_).
   pose proof (NpcDeepLdIqLsuRetire.replay _ _ _ _ _ _ _ u _ _ _ K Nj E W X A ltac:(lia) M' Q' Pu Tu F) as V.
   destruct (Result V) as [St [Res _]].
   destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ u L ltac:(lia))) as [e Hu].
 assert (Later:merged s u v=NpcDeepLdIqLsuCapture.stored (fst(s p)) q).
 { apply (uniform init env s h u n v y q _ L N ltac:(lia) M' NZ Q' Pu Tu).
   intros x Lane. rewrite (NpcDeepLdIqLsuWbp.response _ _ _ _ Hu Q' ltac:(lia) Lane). exact Res. }
 assert (B:NpcDeepLdKeep.state (fst(s p)) q=9).
 { destruct (Z.eq_dec (NpcDeepLdKeep.state (fst(s p)) q) 9) as [B|B];[exact B|].
   exfalso. apply Diff. rewrite Later.
   apply (uniform init env s h p n v z q _ L N ltac:(lia) M NZ Q' Pr Ip).
   intros x Lane. symmetry. exact (exact_data _ _ _ _ H Q' Lane Df (quiet _ _ _ H Q' B)). }
 assert (Sent:NpcDeepLdAg.sent (fst(s p)) q=true).
 { unfold NpcDeepLdAg.sent. unfold present in Pr. unfold NpcDeepLdKeep.state in B. rewrite Pr,B. reflexivity. }
 pose proof (PipelineIntegerWbPorts.exact_ports init env s h p n v z q L N ltac:(lia) M NZ Q' Sent Ip B) as Ports.
 assert (Or:merged s p v=fold_right Z.lor 0 (PipelineLoadBits.responses (fst(s p)) q)).
 { unfold merged. apply (PipelineLoadBits.criteria _ _ _ Ports).
   apply (PipelineLoadBits.criteria _ _ _ (fun _=>iff_refl _)). reflexivity. }
 intros Q Hr. destruct (proj1 Hr p ltac:(lia)) as (R&Ir&_).
 pose proof (proj1 (CsrPathIqLoadResult.selected _ _ _ _ p n v z L N ltac:(lia) M)) as P.
 assert (Nu:StqFastTypeQPlain.no_atomic s p) by (intros t b Y0;apply N;lia).
 pose proof (prefix _ _ _ _ p L ltac:(lia)) as Kp.
 destruct (NpcDeepTagUnited.maintained _ _ _ _ Kp Nu (FrontRetired.pending _ _ _ _ Kp Nu)) as [Dr [_ Fs]].
 assert (Act:forall b,0<=b<64 -> active s p b).
 { intros b Qb. exact (NpcDeepLdIssue.maintained _ _ _ _ _ Kp Qb Dr Fs (CsrPathIqLoadPending.closes _ _ _ _ Kp Nu)). }
 pose proof (NpcDeepLdDistinct.exclusive _ _ _ p q r n (prefix _ _ _ _ (S p) L ltac:(lia)) P Q'
   (Act _ Q') Pr Ip Q (Act _ Q) R Ir) as Eq. subst r.
 refine (conj Span (conj B (conj St _))).
 destruct (NpcDeepLdIqLsuPick.source _ _ _ _ H Z B) as (r&I&Ta&Fa&_).
 assert (Match:matches (fst(s p)) q r=true) by (unfold matches;rewrite Ta,Fa,Z.eqb_refl;reflexivity).
 unfold NpcDeepLdIqLsuCapture.stored in Later. rewrite Df in Later. cbn [andb] in Later.
 rewrite (matched_word _ _ _ _ H Q' I Match),(NpcDeepLdIqLsuMux.delivered _ _ _ H Q') in Later.
 assert (Member:In r (NpcDeepLdIqLsuPriority.inputs (fst(s p)) q)) by (apply filter_In;auto).
 unfold PipelineLoadBits.responses in Or |- *.
 destruct (NpcDeepLdIqLsuPriority.inputs (fst(s p)) q) as [|b tail] eqn:List;[contradiction|].
 unfold NpcDeepLdIqLsuMux.result in Later.
 rewrite (PipelineLoadEqual.head _ _ NpcDeepLdIqLsuDirect.portset _ _ List) in Later.
 cbn [map fold_right] in Or |- *. rewrite <-Later in Or |- *.
 eexists. split;[reflexivity|]. split;[exact Or|]. split.
 - rewrite Or. apply Z.bits_inj. intro t. rewrite !Z.lor_spec. destruct (Z.testbit (merged s u v) t);simpl;auto using Bool.orb_false_r.
 - intro Nil. rewrite Nil in Or. cbn [fold_right] in Or. rewrite Z.lor_0_r in Or. contradiction.
Qed.
End PipelineIntegerWbData.
