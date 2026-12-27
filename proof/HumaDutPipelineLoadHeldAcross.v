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
Module PipelineLoadHeldAcross.
Import NpcDeepLdKeep PipelineLoadEntry PipelineLoadHeldMeta.
Definition settled d q:=buffered d q \/ PipelineLoadWordMux.cached d q=true.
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
   destruct C as [C|C];[unfold buffered in C;rewrite Row,Eq in C;lia|].
   pose proof (PipelineLoadNoTakeCache.source _ _ _ H Q C) as State.
   rewrite Row,Eq in State. lia.
 - destruct (PipelineL1Unique.rp _ u ltac:(lia) Active) as [Rp Eq].
   pose proof (proj1 (PipelineRpUnique.replay _ _ (u-4)%nat H ltac:(lia) Rp)) as Res.
   pose proof (proj1 (NpcDeepLdIqRpResident.maintained _ _ _ _ Prev
       ltac:(intros a b B;apply NA;lia) Pos) (u-4)%nat ltac:(lia) Res) as Live.
   change (NpcDeepLdIqRpLive.live (fst(s p)) (PipelineL1Unique.at_rp (fst(s p)) (u-4)%nat)) in Live.
   rewrite <-Eq,<-Row in Live. destruct Live as [_ [State Vacant]].
   destruct C as [C|C];[unfold buffered in C;lia|].
   rewrite (proj2 (PipelineLoadNoTakeCache.quiet_or_vacant _ _ _ H Q (or_intror Vacant) ltac:(lia))) in C.
   discriminate.
Qed.
Lemma advance init env s p q:DutTrace.legal init env s (S p) ->
 StqFastTypeQNoA.rv32im s (S p) -> (0<p)%nat -> 0<=q<64 ->
 settled (fst(s p)) q -> buffered (fst(s(S p))) q ->
 meta (fst(s(S p))) q=meta (fst(s p)) q.
Proof.
 intros L N P Q D E.
 pose proof (NpcDeepLdIqLsuBack.fresh _ _ _ _ _ L (StqFastTypeQNoA.plain _ _ _ _ L N) Q (PipelineLoadEntryPf.sent_group _ _ E)) as A.
 pose proof (exclusive _ _ _ _ _ L N P Q D) as X.
 assert (B:1<state (fst(s p)) q).
 { destruct D as [D|D];[unfold buffered in D;lia|].
   destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [a H].
   pose proof (PipelineLoadNoTakeCache.source _ _ _ H Q D). lia. }
 pose proof (accepted _ _ _ _ _ L N P Q B) as R.
 unfold meta,ExLoadAgUpdate.stored.
 rewrite (PipelineLoadPaHistory.stable _ _ _ _ _ L Q),(PipelineLoadPaVa.update _ _ _ _ _ L Q A),
  (ExLoadAgUpdate.on_trace _ _ _ _ _ L Q),A,X,R. unfold ExLoadAgUpdate.stored. now rewrite Zmod_mod.
Qed.
Lemma continued init env s k t q:DutTrace.legal init env s k ->
 StqFastTypeQNoA.rv32im s k -> 0<=q<64 -> (0<t<k)%nat ->
 (forall u,(t<u<=k)%nat -> buffered (fst(s u)) q) -> PipelineLoadWordMux.cached (fst(s t)) q=true ->
 meta (fst(s k)) q=meta (fst(s t)) q.
Proof.
 induction k as [|p IH];[intros;lia|].
 intros L N Q T V X.
 destruct (Nat.eq_dec t p) as [->|D];[exact (advance _ _ _ _ _ L N ltac:(lia) Q (or_intror X) (V (S p) ltac:(lia)))|].
 rewrite (advance _ _ _ _ _ L N ltac:(lia) Q (or_introl (V p ltac:(lia))) (V (S p) ltac:(lia))).
 refine (IH (DutEdge.previous _ _ _ _ L) ltac:(intros a b S0;apply N;lia) Q ltac:(lia) _ X).
 intros u U. apply V;lia.
Qed.
Import PipelineLoadHeldStep PipelineLoadHeldWindow PipelineLoadHeldDecode PipelineLoadHeldMux
 WbRobRetained NpcDeepLdIqLsuDataGate NpcDeepLdKeep.
Definition original st q:=
 if state st q=?9 then next st q else
 if awake st q then NpcDeepLdIqLsuBank.val st q 10%nat else NpcDeepLdIqLsuBank.val st q 3%nat.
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
Lemma values t:origin s q (S t) k -> state (fst(s(S t))) q=9 -> (0<t)%nat -> PipelineLoadWordMux.cached (fst(s t)) q=true ->
 ExLoadAgUpdate.stored (fst(s t)) q=LoadHistory.funct3 op /\ word (fst(s t)) (LdOwnerRead.ff q 9) mod 4=va mod 4.
Proof.
 intros O St Pos C.
 pose proof (PipelineLoadField.source _ _ _ _ L E N Tr K _ _ T) as Contract.
 pose proof (proj1 (ExLoadAgFinal.retire _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L)
   ltac:(destruct T;lia) (proj1 (Slots.on_trace _ _ _ _ L)) K Contract)) as PA.
 pose proof Addr as Field. unfold PipelineLoadField.address in Field.
 rewrite (proj1 (ExLoadFields.on_trace _ _ _ _ _ (DutEdge.previous _ _ _ _ L)
   (proj1 (Slots.on_trace _ _ _ _ L)))),PA,(PipelineLoadFieldReference.address _ _ _ _ L E N Tr Arb K) in Field.
 destruct Contract as (r&c&u&a&G&_&AG&U).
 destruct (PipelineLoadMatch.unique _ _ _ _ _ _ _ T G) as [<- <-].
 assert (Stored:ExLoadAgUpdate.stored (fst(s k)) q=LoadHistory.funct3 op mod 8).
 { rewrite (ExLoadAgHistory.propagated _ _ _ _ _ _ _ M Q AG).
   rewrite (proj2 (ExLoadAgFinal.same_owner _ _ _ _ _ _ _ _ M (proj1 (proj2 T)) AG)) in U.
   unfold op,x,i. rewrite <- U. reflexivity. }
 change (snd (PipelineLoadPaStep.result (fst(s k)) q)=PipelineStorePhysical.compose old i va) in Field.
 destruct O as [Time [_ Path]].
 assert (V:forall u,(t<u<=k)%nat -> buffered (fst(s u)) q).
 { intros time Bound. unfold buffered. destruct (Nat.eq_dec time (S t)) as [->|Ne];[auto|].
   pose proof (Path time ltac:(lia)) as Y. unfold ordinary in Y. tauto. }
 pose proof (continued _ _ _ k t q M Np Q ltac:(lia) V C) as Z.
 unfold PipelineLoadHeldMeta.meta in Z. injection Z as F _ _ A.
 split.
 - rewrite <-F,Stored. apply PipelineLoadNormalCache.decoded;exact K.
 - change (word (fst(s k)) (LdOwnerRead.ff q 9) mod 2^32=PipelineStorePhysical.compose old i va) in Field. change (word (fst(s k)) (LdOwnerRead.ff q 9) mod 2^32=word (fst(s t)) (LdOwnerRead.ff q 9) mod 2^32) in A. rewrite A in Field.
   rewrite <-(PipelineLoadNormalCache.offset old i va),<-Field,PipelineLoadNormalCache.low. reflexivity.
Qed.
End Report. End PipelineLoadHeldAcross.
