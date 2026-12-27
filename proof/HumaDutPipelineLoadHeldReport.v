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
Module PipelineLoadHeldReport.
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
Let PF:NpcDeepLdIqLsuFault.failed d q=false:=PipelineLoadPf.by_opcode _ _ _ _ k b L E N Tr
 (StqFastTypeStore.load_opcode _ K) T.
Lemma mode:state d q<>9 -> PipelineLoadWordMux.device d q=false -> state d q=6.
Proof.
 intros X D. pose proof (PipelineLoadAgReady.sent _ _ _ _ _ _ M (proj1(proj2 T))) as Z.
 unfold NpcDeepLdResponse.returning in Z. cbv zeta in Z. rewrite !orb_true_iff,!Z.eqb_eq in Z.
 fold d q in Z. destruct Z as [[Y|Y]|Y];[exact Y| |contradiction].
 destruct (Frame.at_edge _ _ _ _ M) as [g H].
 destruct (PipelineLoadChannel.channel _ _ _ _ _ _ M (proj1 (proj2 T))) as (c&e&I&W&_&A).
 pose proof (PipelineLoadDeviceSeen.source g d q c e H Q I W A Y). congruence.
Qed.
Lemma values t:origin s q t k -> PipelineLoadWordMux.cached (fst(s t)) q=true ->
 ExLoadAgUpdate.stored (fst(s t)) q=LoadHistory.funct3 op /\ word (fst(s t)) (LdOwnerRead.ff q 9) mod 4=va mod 4.
Proof.
 intros O C.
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
 pose proof (PipelineLoadHeldMeta.held _ _ _ _ _ _ M Np Q O (or_intror C)) as Z.
 unfold PipelineLoadHeldMeta.meta in Z. injection Z as F _ _ A.
 split.
 - rewrite <-F,Stored. apply PipelineLoadNormalCache.decoded;exact K.
 - change (word (fst(s k)) (LdOwnerRead.ff q 9) mod 2^32=PipelineStorePhysical.compose old i va) in Field. change (word (fst(s k)) (LdOwnerRead.ff q 9) mod 2^32=word (fst(s t)) (LdOwnerRead.ff q 9) mod 2^32) in A. rewrite A in Field.
   rewrite <-(PipelineLoadNormalCache.offset old i va),<-Field,PipelineLoadNormalCache.low. reflexivity.
Qed.
Definition supports t:=let z:=fst(s t) in busy z q=true /\ awake z q=false.
Lemma automatic t:origin s q t k -> supports t ->
 PipelineLoadBoundary.formatted env s j k q.
Proof.
 intros O [B A]. destruct (PipelineLoadHeldWindow.stable _ _ _ _ _ _ M Np Q O PF) as [Pair F].
 pose proof O as [Time [_ Path]]. pose proof (Path (S t) ltac:(lia)) as Ord.
 pose proof (prefix _ _ _ _ (S t) M ltac:(lia)) as P.
 destruct (ExLoadMux.frame _ _ _ _ (DutEdge.previous _ _ _ _ P)) as [g [H U]].
 pose proof (hit _ _ _ H Q B) as Cache.
 pose proof (PipelineLoadNoTakeCache.source _ _ _ H Q Cache) as S0.
 pose proof (NpcDeepLdIqLsuBack.fresh _ _ _ _ _ P (StqFastTypeQNoA.plain _ _ _ _ P ltac:(intros y m J;apply Np;lia)) Q (sent _ _ Ord)) as Fresh.
 pose proof (PipelineLoadHeldCapture.capture _ _ _ _ _ P Q Fresh F ltac:(lia)) as R.
 rewrite (NpcDeepLdIqLsuResult.on_trace _ _ _ _ _ P Q),Fresh,(PipelineLoadHeldMux.value _ _ _ H Q),A,B in R.
 fold (next (fst(s t)) q) in R.
 destruct (values t O Cache) as [Code Off].
 rewrite (decode _ _ _ _ H U Q K Code B) in R.
 unfold pair,sample in Pair. injection Pair as Result Raw.
 pose proof (Path k ltac:(lia)) as V.
 destruct (Frame.at_edge _ _ _ _ M) as [h V0].
 pose proof (proj1 (PipelineLoadTake.inactive _ _ _ V0 Q (inactive _ _ _ _ _ M Q V))) as Dev.
 rewrite PipelineLoadBoundary.format. unfold PipelineLoadPhysicalData.matches. cbv zeta.
 rewrite Dev,(proj2 (Z.eqb_neq (state (fst(s k)) q) 9) ltac:(unfold ordinary in V;lia)),Result,Raw,R,(PipelineLoadHeldMux.read _ _ _ H Q B).
 unfold PipelineLoadExtract.lane. rewrite !PipelineLoadRealign.offset. unfold PipelineLoadRealign.off. now rewrite Off.
Qed.
End Report.
End PipelineLoadHeldReport.
