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
From Huma Require Import HumaDutPipelineLoadFwdRaw HumaDutPipelineLoadFinalSample.
Module PipelineLoadFwdSingle.
Import PipelineLoadFinalSample PipelineLoadFwdPlace.
Lemma predict init env s p l op:DutTrace.legal init env s (S p) ->
 (14<=l<18)%nat -> LoadHistory.loads op=true ->
 let d:=fst(s p) in PipelineLoadDirect.chosen d l=true ->
 (PipelineLoadDirect.fn d l=LoadHistory.funct3 op \/ word d (id (src l))<128) ->
 Forward.predict d l=PipelineLoadExtract.extract op (word d (id (src l)) mod 2^32).
Proof.
 intros M I K d Y F.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ M)) as [g H].
 destruct (proj1 (PipelineLoadExpand.ports _ I)) as (_&_&R&_).
 assert (B:0<=word d (id (src l))<2^32) by exact (proj1 (PhysicalPc.get _ _ H _ _ _ _ R)).
 rewrite (Z.mod_small _ _ B). destruct F as [F|F];[|apply Forward.same;lia].
 unfold d in *. rewrite <- (Forward.value _ _ _ _ _ M I Y).
 rewrite (PipelineLoadDirect.value _ _ _ _ _ _ M I K).
 - unfold PipelineLoadDirect.shifted. rewrite Y. reflexivity.
 - unfold PipelineLoadDirect.field. now rewrite Y.
Qed.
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
Hypothesis Arb:CsrIrq.arbitration old st.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.
Hypothesis Addr:PipelineLoadField.address env s j.
Let va:=PipelineLoadEffective.address env s j.
Let op:=LoadHistory.key x.
Let n:=ExLoadRetire.robno old i.
Lemma sampled p b (Fin:ExLoadLast.final s j n (S p) b) (NZ:bitSlice x 7 12<>0):
 let d:=fst(s p) in let e:=fst(s(S p)) in let q:=ExLoadAgIssue.slot e b in
 NpcDeepLdKeep.state e q=9 -> forall l,(14<=l<18)%nat ->
 PipelineWriteLaunch.wbd d q l -> word d (NpcDeepLdIqLsuHasData.status l)<>2 ->
 PipelineLoadExtract.extract op (PipelineLoadExtract.lane (PipelineLoadPhysicalData.raw e q) va)=
 PipelineLoadExtract.extract op (word d (id (src l)) mod 2^32).
Proof.
 intros d e q V l I W Good.
 pose proof (WbRobRetained.prefix _ _ _ _ (S p) L ltac:(destruct Fin;lia)) as M.
 assert (Np:StqFastTypeQNoA.rv32im s (S p)) by (intros r m X;apply N;destruct Fin;lia).
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ M (proj1 (proj2 Fin)))) as Q.
 destruct (PipelineLoadField.source _ _ _ _ L E N Tr K _ _ Fin) as (k&c&u&a&G&_&AG&_).
 destruct (PipelineLoadMatch.unique _ _ _ _ _ _ _ Fin G) as [<- <-].
 destruct AG as [Alloc [Time [Age _]]]. apply LdOwnerHistory.most_recent in Alloc as (_&_&D).
 destruct p as [|h];[lia|].
 destruct (PipelineLoadFlushIssued.available _ _ _ _ L E N0 Tr K (S(S h)) b Fin NZ) as [_ [Sent _]].
 pose proof (PipelineLoadPending.prior _ _ _ _ M h q ltac:(lia) Q Sent V) as Pos.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ M Np) as NA.
 pose proof (PipelineLoadPending.exclusive _ _ _ _ M NA h q ltac:(lia)) as One.
 destruct (PipelineLoadFwdRaw.trace _ _ _ _ _ _ M Np Q One I V W Good) as [F R].
 pose proof (PipelineLoadPaActual.offset _ _ _ _ L E N0 Tr Arb K _ _ Fin Addr) as Eq.
 pose proof (PipelineLoadPaVa.update _ _ _ _ _ M Q (D (S h) ltac:(lia))) as Va.
 rewrite F in Va. unfold PipelineLoadPaVa.current in Va.
 pose proof (f_equal (fun z=>z mod 4) Va) as X. cbn beta in X.
 rewrite !PipelineLoadNormalCache.low in X. fold d e q in R,X,Eq. fold va in Eq.
 rewrite R. unfold PipelineLoadRealign.position,PipelineLoadRealign.off. rewrite <- X,Eq.
 exact (PipelineLoadFlushData.aligned _ _ _ _ L E N0 Tr Arb K _).
Qed.
Definition matching d l:=word d (NpcDeepLdIqLsuHasData.status l)<>2 /\
 (PipelineLoadDirect.fn d l=LoadHistory.funct3 op \/ word d (id (src l))<128).
Theorem single p b (Fin:ExLoadLast.final s j n (S p) b) (NZ:bitSlice x 7 12<>0):
 let d:=fst(s p) in let e:=fst(s(S p)) in let q:=ExLoadAgIssue.slot e b in
 NpcDeepLdKeep.state e q=9 -> forall r,PipelineLoadLaunchSet.lanes d q=[r] ->
 let l:=PipelineWriteDuplicate.index_of r in PipelineLoadDirect.chosen d l=true ->
 matching d l ->
 ports env s j (S p) q=[PipelineLoadExtract.extract op (PipelineLoadExtract.lane (PipelineLoadPhysicalData.raw e q) va)].
Proof.
 intros d e q V r A l Y [Good F].
 pose proof (WbRobRetained.prefix _ _ _ _ (S p) L ltac:(destruct Fin;lia)) as M.
 pose proof (PipelineLoadLaunchSet.exact_lanes _ _ _ _ _ M
    (PipelineLoadNormalPort.lane _ _ _ _ _ _ M (proj1 (proj2 Fin)) V)) as X.
 fold d e q in X. rewrite A in X.
 assert (U:In r (NpcDeepLdIqLsuPriority.inputs e q)) by (rewrite X;now left).
 apply filter_In in U as [J T].
 destruct (PipelineWriteDuplicate.layout _ J) as [I [B C]].
 unfold NpcDeepLdIqLsuPriority.matches in T. rewrite B,C,andb_true_iff,Z.eqb_eq in T.
 destruct (PipelineWriteLaunch.launch _ _ _ _ _ _ M I (proj1 T) (proj2 T)) as [W|[Z _]].
 2:{ change (PipelineLoadDirect.chosen d l=false) in Z. congruence. }
 pose proof (sampled _ _ Fin NZ V l I W Good) as Z. fold d e q in Z. rewrite Z.
 unfold ports. cbn [Nat.pred]. fold d. rewrite A. cbn [map]. unfold predicted. cbn [Nat.pred]. fold d l op.
 rewrite Y. f_equal. exact (predict _ _ _ _ _ _ M I K Y F).
Qed.
End Report.
End PipelineLoadFwdSingle.
