From Huma Require Import HumaDutPipelineStoreRound.
From Huma Require Import HumaDutPipelineLoadHeldAutomatic.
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
From Huma Require Import HumaDutPipelineLoadTwin HumaDutPipelineLoadPending
 HumaDutPipelineLoadUnique HumaDutNpcDeepLdIqLsuTlCheck HumaDutNpcDeepLdIqLsuPick
 HumaDutNpcDeepLdIqLsuPriority HumaDutExLoadQueue HumaDutPipelineWriteConflict
 HumaDutNpcDeepLdIqLsuClean HumaDutNpcDeepLdAg HumaDutArbResults.
From Huma Require Import HumaDutPipelineLoadFwdSingle HumaDutPipelineLoadFinalSample.
From Huma Require Import HumaDutPipelineWriteMixed HumaDutPipelineLoadFwdStatus HumaDutPipelineWriteRows.
From Huma Require Import HumaDutPipelineLoadFwdFinal HumaDutPipelineWriteLaunch HumaDutNpcDeepLdWindow.
From Huma Require Import HumaDutPipelineLoadMerge.
From Huma Require Import HumaDutPipelineLoadPair HumaDutPipelineWriteFault.
From Huma Require Import HumaDutPipelineLoadHeldContention HumaDutPipelineLoadHeldAutomatic
 HumaDutPipelineLoadPortReport.
Module PipelineLoadPortFree.
Import PipelineLoadFinalSample PipelineLoadFwdPlace PipelineLoadPortReport.
Lemma free init env s p q l:DutTrace.legal init env s (S p) -> 0<=q<64 ->
 let d:=fst(s p) in NpcDeepLdKeep.state (fst(s(S p))) q=9 ->
 flag d (PipelineWriteRows.bank true q)=true ->
 PipelineEpochWinner.winner d q l -> PipelineLoadDirect.chosen d l=false.
Proof.
 intros M Q d V Bank (I&S0&_).
 exact (PipelineLoadHeldContention.free _ _ _ _ _ l M Q I V
    (PipelineLoadNormalPort.cache _ _ _ _ _ M Q V Bank) S0).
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
(* A winning cache port cannot be preempted by a forwarded load.  Every
   required bit therefore participates.  Only extra low-priority bits matter. *)
Definition merge_case k q:=
 let d:=fst(s(Nat.pred k)) in forall l,PipelineEpochWinner.winner d q l ->
 forall r,lower_lane env s j k d q l r ->
 let w:=PipelineWriteDuplicate.index_of r in
 (PipelineWriteFault.current d q w=false \/ lap_time s k q) ->
 Z.lor (fragment env s j (raw d w)) (fragment env s j (raw d l))=fragment env s j (raw d l).
Lemma merge_exact p q:DutTrace.legal init env s (S p) -> 0<=q<64 ->
 NpcDeepLdKeep.state (fst(s(S p))) q=9 -> flag (fst(s p)) (PipelineWriteRows.bank true q)=true ->
 (PipelineLoadPortReport.merge_case env s j (S p) q <-> merge_case (S p) q).
Proof.
 intros M Q V Bank. split.
 - intros F l W r R w _. exact (proj1 (extra_exact env s j (S p) _ q l eq_refl) (proj1 (F l W)) r R).
 - intros G l W. split.
   + cbv zeta. apply (proj2 (extra_exact env s j (S p) _ q l eq_refl)).
     intros r R. apply (G l W r R).
     destruct (PipelineWriteFault.current _ _ _) eqn:C;[right|now left].
     exact (current_time env s j (S p) _ q l r eq_refl R C).
   + cbv zeta. intro Y. pose proof (free _ _ _ _ _ _ M Q V Bank W) as Np. cbn [Nat.pred] in Y. rewrite Np in Y. discriminate.
Qed.
Definition check k q:=
 let d:=fst(s(Nat.pred k)) in let e:=fst(s k) in
 if NpcDeepLdKeep.state e q=?9 then
   if flag d (PipelineWriteRows.bank true q) then
     (generation env s k q -> merge_case k q)
   else True
 else if PipelineLoadWordMux.device e q then PipelineLoadBoundary.formatted env s j k q
      else PipelineLoadHeldAutomatic.check env s j k q.
Definition returned:=bitSlice x 7 12<>0 -> forall k b,ExLoadLast.final s j n k b ->
 check k (ExLoadAgIssue.slot (fst(s k)) b).
Definition delivery:=loading env s j -> uncontested env s j \/ returned.
Lemma per k b:ExLoadLast.final s j n k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 (PipelineLoadPortReport.check env s j k q <-> check k q).
Proof.
 intros Fin q. pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(destruct Fin;lia)) as M.
 destruct k as [|p];[pose proof (proj1 (proj1 (proj2 Fin))) as X;rewrite (ExLoadLast.reset_zero _ _ _ M) in X;discriminate|].
 unfold PipelineLoadPortReport.check,check. cbv zeta. cbn [Nat.pred].
 destruct (Z.eqb_spec (NpcDeepLdKeep.state (fst(s(S p))) q) 9) as [V|V].
 - destruct (flag _ _) eqn:Bank;[|reflexivity].
   pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ M (proj1 (proj2 Fin)))) as Q.
   rewrite (merge_exact p q M Q V Bank). reflexivity.
 - reflexivity.
Qed.
Lemma equivalent:PipelineLoadPortReport.returned env s j <-> returned.
Proof.
 split;intros G NZ k b Fin;[apply (proj1 (per k b Fin))|apply (proj2 (per k b Fin))];exact (G NZ k b Fin).
Qed.
Lemma delivery_iff:PipelineLoadPortReport.delivery env s j <-> delivery.
Proof. unfold PipelineLoadPortReport.delivery,delivery. rewrite equivalent. reflexivity. Qed.
Lemma aligned:observed_return env s j <-> returned.
Proof. exact (iff_trans (PipelineLoadPortReport.aligned _ _ _ _ L E N0 Tr Arb K Addr) equivalent). Qed.
Lemma combined:PipelineLoadDeliveryExact.delivered env s j <-> returned.
Proof. exact (iff_trans (PipelineLoadPortReport.combined _ _ _ _ L E N0 Tr Arb K Addr) equivalent). Qed.
End Report.
End PipelineLoadPortFree.
