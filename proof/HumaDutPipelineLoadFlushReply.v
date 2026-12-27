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
Module PipelineLoadFlushReply.
Import WbRobRetained PipelineLoadChannel.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis Tr:LdEnable.trap old=false.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.

Let n:=RobPhysical.index old i.
Let a:=Prf.preg old i.
Variables (k:nat) (b:ExLoadTree.payload).
Hypothesis T:ExLoadLast.final s j (ExLoadRetire.robno old i) k b.
Let data:=fst(s k).
Let q:=ExLoadAgIssue.slot data b.
Lemma localize:bitSlice x 7 12<>0 -> PipelineLoadFormat.boundary data q -> PipelineLoadBus.accepts env s j k.
Proof.
 intros NZ D r R S0 Y V.
 destruct (PipelineLoadFlushIssued.available _ _ _ _ L E N0 Tr K k b T NZ) as (A&B&X&_).
 pose proof (proj1 T) as Time.
 pose proof (prefix _ _ _ _ k L ltac:(lia)) as P.
 pose proof (proj1 (PipelineLoadFlushIssued.after _ _ _ _ L E N0 Tr K k b T)) as Time0.
 assert (NA:StqFastTypeQPlain.no_atomic s k).
 { intros p l G. apply (StqFastTypeQNoA.plain _ _ _ _ L N0). lia. }
 destruct (NpcDeepTagUnited.maintained _ _ _ _ P NA (FrontRetired.pending _ _ _ _ P NA)) as [Dr [_ G]].
 assert (O:forall u,0<=u<64 -> NpcDeepLdWindow.active s k u).
 { intros u W. exact (NpcDeepLdIssue.maintained _ _ _ _ _ P W Dr G (CsrPathIqLoadPending.closes _ _ _ _ P NA)). }
 pose proof (NpcDeepLdDistinct.exclusive _ _ _ k q r _ (prefix _ _ _ _ (S k) L ltac:(lia)) (proj1 Time0)
   A (O _ A) (proj1 (andb_prop _ _ B)) X R (O _ R) (proj1 (andb_prop _ _ S0)) Y) as H.
 subst r. exact (D V).
Qed.
Hypothesis NZ:bitSlice x 7 12<>0.
Theorem merged:ExLoadReplay.read s j i=PipelineLoadBoundary.merged data a.
Proof.
 destruct (PipelineLoadFlushIssued.issued _ _ _ _ L E N0 Tr K k b T NZ) as [z M].

 destruct (PipelineLoadFlushIssued.available _ _ _ _ L E N0 Tr K k b T NZ) as (_&_&_&_&A).
 destruct (PipelineLoadFlushIssued.after _ _ _ _ L E N0 Tr K k b T) as (Time&U&R&Done).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (RobPhysical.event _ _ _ _ _ L E) as (I0&V&_).
 pose proof (eq_sym (WbRobRetained.slot_tag _ _ i H V I0)) as Z0.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ L N0) as NA.
 unfold ExLoadReplay.read.
 change ((if a=?0 then 0 else ExLoadReplay.replay s a j)=PipelineLoadBoundary.merged data a).
 rewrite (proj2 (Z.eqb_neq a 0) A),<-(ExLoadReplay.replace_replay _ _ _ _ _ P).
 refine (PipelineLoadBoundary.last s k a j z (proj2 Time) _ _ _).
 - intros p B. destruct (Nat.eq_dec p j) as [->|Ne].
   + exact (WbRobCommit.running _ _ _ _ P (proj1(proj2 E))).
   + exact (WbRobCommit.running _ _ _ _ (prefix _ _ _ _ p L ltac:(lia)) (proj1 (R p ltac:(lia)))).
 - rewrite (ExLoadReplay.replace_results _ _ _ _ _ (prefix _ _ _ _ k L ltac:(lia))).
   exact (NpcDeepLdIqLsuStable.present _ _ _ _ M).
 - intros p y B G. destruct (StateNextProducer.origin _ _ _ _ a y (prefix _ _ _ _ p L ltac:(lia)) A G) as [m Y].
   destruct (PipelineLoadHeld.single _ _ _ _ k n a z L NA Time A Z0 M U R Done p m y ltac:(lia) Y) as [-> [-> _]].
   lia.
Qed.
Hypothesis Allowed:PipelineLoadConsensus.agrees data n.
Lemma selected z:StateNextProducer.mem_result data n a z -> z=PipelineLoadReply.payload data q.
Proof.
 intro M.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ L N0) as NA.
 destruct (PipelineLoadFlushIssued.available _ _ _ _ L E N0 Tr K k b T NZ) as [Q [Sent [Tag _]]].
 pose proof (proj1 T) as Time.
 destruct (NpcDeepLdIqLsuClean.recover _ _ _ _ k n a z q L NA ltac:(lia) M Q
   (proj1 (andb_prop _ _ Sent)) Tag) as [Z Lane].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ k L ltac:(lia))) as [d H].
 unfold PipelineLoadReply.payload. destruct (NpcDeepLdKeep.state data q=?9) eqn:E0.
 - apply Z.eqb_eq in E0.
   exact (NpcDeepLdIqLsuConsistent.selected _ _ _ _ H Lane E0
      (proj2 (PipelineLoadConsensus.equivalent _ _ _ _ k _ _ _ L NA ltac:(lia) M) Allowed q Q Sent Tag E0)).
 - exact (NpcDeepLdIqLsuWbp.response _ _ _ _ H Q (proj1 (Z.eqb_neq _ _) E0) Lane).
Qed.
Theorem read:ExLoadReplay.read s j i=PipelineLoadReply.payload data q.
Proof.
 destruct (PipelineLoadFlushIssued.issued _ _ _ _ L E N0 Tr K k b T NZ) as [z M].
 pose proof (selected _ M) as Eq.
 destruct (PipelineLoadFlushIssued.available _ _ _ _ L E N0 Tr K k b T NZ) as (_&_&_&_&A).
 destruct (PipelineLoadFlushIssued.after _ _ _ _ L E N0 Tr K k b T) as (Time&U&R&Done).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (RobPhysical.event _ _ _ _ _ L E) as (I0&V&_).
 pose proof (eq_sym (WbRobRetained.slot_tag _ _ i H V I0)) as Z0.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ L N0) as NA.
 unfold ExLoadReplay.read.
 change ((if a=?0 then 0 else ExLoadReplay.replay s a j)=PipelineLoadReply.payload data q).
 rewrite (proj2 (Z.eqb_neq a 0) A),<-(ExLoadReplay.replace_replay _ _ _ _ _ P),<-Eq.
 refine (NpcDeepLdIqLsuStable.value s k a j z (proj2 Time) _ _ _).
 - intros p B. destruct (Nat.eq_dec p j) as [->|Ne].
   + exact (WbRobCommit.running _ _ _ _ P (proj1(proj2 E))).
   + exact (WbRobCommit.running _ _ _ _ (prefix _ _ _ _ p L ltac:(lia)) (proj1 (R p ltac:(lia)))).
 - rewrite (ExLoadReplay.replace_results _ _ _ _ _ (prefix _ _ _ _ k L ltac:(lia))).
   exact (NpcDeepLdIqLsuStable.present _ _ _ _ M).
 - intros p y B G. destruct (StateNextProducer.origin _ _ _ _ a y (prefix _ _ _ _ p L ltac:(lia)) A G) as [m Y].
   destruct (PipelineLoadHeld.single _ _ _ _ k n a z L NA Time A Z0 M U R Done p m y B Y) as [-> [-> _]].
   destruct Y as [Y|Y].
   + exfalso. exact (PipelineWriteConflict.distinct _ _ _ _ a a n y z (prefix _ _ _ _ (S k) L ltac:(lia))
       ltac:(intros u l J;apply NA;lia) Y M).
   + exact (eq_trans (selected _ Y) (eq_sym Eq)).
Qed.
End Report.
End PipelineLoadFlushReply.
