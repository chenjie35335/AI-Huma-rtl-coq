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
From Huma Require Import HumaDutPipelineLoadHeldWakeBus.
From Huma Require Import HumaDutPipelineLoadHeldClear HumaDutPipelineLoadHeldBlock
 HumaDutPipelineLoadHeldWakeFinal HumaDutPipelineLoadHeldWakeRead HumaDutPipelineLoadHeldEarlyFinal
 HumaDutNpcDeepLdIqLsuPriority HumaDutNpcDeepLdIqLsuPick HumaDutNpcDeepLdWrite HumaDutExLoadQueue
 HumaDutNpcDeepLdMask HumaDutNpcDeepLdIqLsuDataGate.
From Huma Require Import HumaDutPipelineLoadNoTakeState.
From Huma Require Import HumaDutPipelineLoadHeldKind HumaDutPipelineLoadHeldMm.
From Huma Require Import HumaDutPipelineLoadHeldEntry HumaDutNpcDeepLdIqLsuTlCheck
 HumaDutPipelineLoadFwdStatus HumaDutPipelineLoadFwdRaw HumaDutPipelineLoadFwdCode HumaDutPipelineLoadFwdPlace
 HumaDutPipelineLoadUnique HumaDutPipelineLoadPending HumaDutNpcDeepLdIqLsuHasData HumaDutPipelineWriteDuplicate
 HumaDutPipelineWriteLaunch HumaDutPipelineLoadDirect HumaDutPipelineLoadNormalPort HumaDutPipelineLoadSelect
 HumaDutPipelineLoadOffsetData HumaDutPipelineWriteIndex HumaDutPipelineLoadRawPins HumaDutPipelineLoadHeldEarlyCode
 HumaDutNpcDeepLdIqLsuDirect HumaDutPipelineLoadBits.
From Huma Require Import HumaDutPipelineLoadLaunchSet HumaDutPipelineEpochWinner HumaDutPipelineWriteDcl
 HumaDutPipelineWriteRsMux HumaDutPipelineWriteRsPins HumaDutPipelineWriteL3 HumaDutPipelineLoadHeldPriority
 HumaDutPipelineWriteState.
From Huma Require Import HumaDutPipelineLoadHeldContention HumaDutPipelineLoadHeldReduced HumaDutPipelineWriteL3.
From Coq Require Import Sorting.Sorted.
Module PipelineLoadHeldAutomatic.
Import PipelineWriteDuplicate PipelineLoadHeldPriority.
Definition ge r s:=(index_of s<=index_of r)%nat.
Lemma descending:StronglySorted ge ExLoadQueue.lanes.
Proof. unfold ExLoadQueue.lanes. repeat (apply SSorted_cons || apply SSorted_nil || apply Forall_cons || apply Forall_nil);unfold ge;vm_compute;lia. Qed.
Lemma maximum f xs r tail:StronglySorted ge xs -> filter f xs=r::tail ->
 forall z,In z (r::tail) -> ge r z.
Proof.
 intro G. induction G as [|a xs G IH Sorted];[discriminate|].
 cbn [filter]. destruct (f a);[|apply IH]. intros E. injection E as -> <-.
 intros z [<-|Z];[unfold ge;lia|]. apply filter_In in Z as [Z _]. exact (proj1 (Forall_forall _ _) Sorted z Z).
Qed.
Lemma exists_lane m:(14<=m<18)%nat -> exists z,In z ExLoadQueue.lanes /\ index_of z=m.
Proof.
 intro I. exists (PipelineLoadDirect.lane m).
 assert (m=14%nat \/ m=15%nat \/ m=16%nat \/ m=17%nat) as [->|[->|[->| ->]]] by lia.
 - split;[right;right;right;left;reflexivity|reflexivity].
 - split;[right;right;left;reflexivity|reflexivity].
 - split;[right;left;reflexivity|reflexivity].
 - split;[left;reflexivity|reflexivity].
Qed.
Lemma port_equal init env s p q l m:DutTrace.legal init env s (S p) -> 0<=q<64 ->
 let d:=fst(s p) in let e:=fst(s(S p)) in
 NpcDeepLdKeep.state e q=9 -> head e q l -> PipelineWriteLaunch.dcl d q l ->
 (14<=m<18)%nat -> PipelineLoadSelect.selected d q m -> l=m.
Proof.
 intros M Q d e V Head Dcl I Sel.
 pose proof (proj1 (launch _ _ _ _ _ _ M Head)) as J.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ M)) as [g H]. fold d in H.
 pose proof (proj1 (proj2 (proj2 Dcl))) as Bank.
 destruct (PipelineEpochWinner.priority _ _ _ _ _ M Q V Bank) as (u&[B [S0 [R _]]]&High).
 fold d in S0,R,High.
 assert (U:u=m) by exact (PipelineLoadSelect.unique _ _ u m ltac:(lia) S0 Sel). subst u.
 pose proof (High l J (PipelineWriteDcl.decoded _ _ _ _ H J Dcl)) as Upper.
 pose proof (PipelineLoadHeldContention.free _ _ _ _ _ m M Q I V
   (PipelineLoadNormalPort.cache _ _ _ _ _ M Q V Bank) Sel) as Free.
 pose proof (PipelineLoadLaunchSet.returned _ _ _ _ H I R Free) as Enable.
 destruct (exists_lane m I) as [z [Z Eq]].
 assert (Active:In z (PipelineLoadLaunchSet.lanes d q)).
 { apply filter_In. split;[exact Z|].
   unfold PipelineLoadLaunchSet.selected,PipelineLoadLaunchSet.slot. cbv zeta. fold d in Free.
   rewrite Eq,Enable,Free,(proj1 (proj2 (proj2 (proj2 R)))),Z.eqb_refl. reflexivity. }
 destruct Head as (r&tail&List&Ar).
 assert (InR:In r (NpcDeepLdIqLsuPriority.inputs e q)) by (rewrite List;now left).
 pose proof (PipelineLoadLaunchSet.exact_lanes _ _ _ _ _ M (ex_intro _ r InR)) as X.
 fold e d in X. rewrite <-X,List in Active.
 pose proof (maximum _ _ _ _ descending List z Active) as Lower.
 unfold ge in Lower. lia.
Qed.
Import PipelineLoadHeldStep PipelineLoadHeldWindow PipelineLoadHeldDecode PipelineLoadHeldMux
 WbRobRetained NpcDeepLdIqLsuDataGate NpcDeepLdKeep.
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
Variables (k:nat) (b:ExLoadTree.payload).
Hypothesis T:ExLoadLast.final s j n k b.
Let d:=fst(s k).
Let q:=ExLoadAgIssue.slot d b.
Let M:DutTrace.legal init env s k:=prefix _ _ _ _ k L ltac:(destruct T;lia).
Let Np:StqFastTypeQNoA.rv32im s k:=fun r m X=>N r m ltac:(destruct T;lia).
Let Q:0<=q<64:=proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ M (proj1 (proj2 T))).
Definition check m r:=forall t,origin s r t m ->
 PipelineLoadWordMux.device (fst(s t)) r=true -> PipelineLoadBoundary.formatted env s j t r.
Theorem exact:state d q<>9 -> PipelineLoadWordMux.device d q=false ->
 (PipelineLoadBoundary.formatted env s j k q <-> check k q).
Proof.
 intros V D. eapply iff_trans;[exact (PipelineLoadHeldReduced.exact _ _ _ _ L E N0 Tr Arb K Addr k b T V D)|].
 split;[intros F t O;exact (proj1 (F t O))|].
 intros F t O. split;[exact (F t O)|].
 intros [_ [S0 _]] l X Y m I Sel Ne.
 destruct t as [|p];[destruct O as [Time _];lia|].
 exfalso. apply Ne. exact (port_equal _ _ _ _ _ _ _ (prefix _ _ _ _ (S p) M ltac:(destruct O as [Time _];lia)) Q S0 X Y I Sel).
Qed.
End Report. End PipelineLoadHeldAutomatic.
