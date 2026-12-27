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
From Huma Require Import HumaDutPipelineLoadHeldLate HumaDutPipelineLoadHeldWakeRead.
Module PipelineLoadHeldWakeFinal.
Import NpcDeepLdKeep NpcDeepLdIqLsuDataGate PipelineLoadHeldWindow.
Lemma accepted init env s p q:DutTrace.legal init env s (S p) ->
 StqFastTypeQNoA.rv32im s (S p) -> (0<p)%nat -> 0<=q<64 ->
 state (fst(s p)) q<>1 -> ExLoadAgUpdate.accepted (fst(s p)) q=false.
Proof.
 intros L N J Q C. destruct (ExLoadAgUpdate.accepted _ _) eqn:T;[|reflexivity].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ L N) as NA.
 pose proof (NpcDeepLdArrival.prior _ _ _ _ _ P Q J T) as F.
 pose proof (NpcDeepLdArrival.launch _ _ _ _ L (proj1 (NpcDeepLdIqLsuSpan.launches _ _ _ _ L NA)) p ltac:(lia) _ Q F) as Y.
 pose proof (NpcDeepLdArmed.armed _ _ _ _ _ P Q Y). lia.
Qed.
Definition fields st q:=(ExLoadAgUpdate.stored st q, PipelineLoadPaVa.current st q).
Lemma advance init env s p q:DutTrace.legal init env s (S p) ->
 StqFastTypeQNoA.rv32im s (S p) -> (0<p)%nat -> 0<=q<64 ->
 ordinary (fst(s(S p))) q -> fields (fst(s(S p))) q=fields (fst(s p)) q.
Proof.
 intros L N P Q E.
 pose proof (NpcDeepLdIqLsuBack.fresh _ _ _ _ _ L (StqFastTypeQNoA.plain _ _ _ _ L N) Q (sent _ _ E)) as A.
 pose proof (PipelineLoadEntryPf.prior _ _ _ _ _ L Q (sent _ _ E) ltac:(unfold ordinary in E;unfold PipelineLoadEntry.buffered;tauto)) as X.
 unfold NpcDeepLdAg.sent in X. apply andb_prop in X as [_ X]. rewrite negb_true_iff,Z.eqb_neq in X.
 pose proof (accepted _ _ _ _ _ L N P Q X) as R.
 unfold fields,ExLoadAgUpdate.stored.
 rewrite (PipelineLoadPaVa.update _ _ _ _ _ L Q A),(ExLoadAgUpdate.on_trace _ _ _ _ _ L Q),A,R.
 unfold ExLoadAgUpdate.stored. now rewrite Zmod_mod.
Qed.
Lemma held init env s k t q:DutTrace.legal init env s k ->
 StqFastTypeQNoA.rv32im s k -> 0<=q<64 -> origin s q t k ->
 fields (fst(s k)) q=fields (fst(s t)) q.
Proof.
 induction k as [|p IH];[intros _ _ _ [T _];lia|].
 intros L N Q [T [B V]].
 rewrite (advance _ _ _ _ _ L N ltac:(lia) Q (V (S p) ltac:(lia))).
 destruct (Nat.eq_dec t p) as [->|D];[reflexivity|].
 refine (IH (DutEdge.previous _ _ _ _ L) ltac:(intros a b S0;apply N;lia) Q _).
 split;[lia|]. split;[exact B|]. intros u U. apply V;lia.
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
Lemma values t:origin s q t k ->
 ExLoadAgUpdate.stored (fst(s t)) q=LoadHistory.funct3 op /\ word (fst(s t)) (LdOwnerRead.ff q 21) mod 4=va mod 4.
Proof.
 intro O.
 pose proof (PipelineLoadField.source _ _ _ _ L E N Tr K _ _ T) as Contract.
 destruct Contract as (r&c&u&a&G&_&AG&U).
 destruct (PipelineLoadMatch.unique _ _ _ _ _ _ _ T G) as [<- <-].
 assert (Stored:ExLoadAgUpdate.stored (fst(s k)) q=LoadHistory.funct3 op mod 8).
 { rewrite (ExLoadAgHistory.propagated _ _ _ _ _ _ _ M Q AG).
   rewrite (proj2 (ExLoadAgFinal.same_owner _ _ _ _ _ _ _ _ M (proj1 (proj2 T)) AG)) in U.
   unfold op,x,i. rewrite <- U. reflexivity. }
 pose proof (held _ _ _ _ _ _ M Np Q O) as Z. unfold fields in Z. injection Z as F A.
 split.
 - rewrite <-F,Stored. apply PipelineLoadNormalCache.decoded;exact K.
 - unfold PipelineLoadPaVa.current in A.
   rewrite <-(PipelineLoadNormalCache.low (word (fst(s t)) (LdOwnerRead.ff q 21))),<-A,PipelineLoadNormalCache.low.
   exact (PipelineLoadPaActual.offset _ _ _ _ L E N0 Tr Arb K _ _ T Addr).
Qed.
Lemma late t:origin s q t k -> let z:=fst(s t) in
 PipelineLoadHeldWakeRead.waking z q -> PipelineLoadHeldLate.early z q=false ->
 PipelineLoadHeldExact.original z q=PipelineLoadExtract.extract op (PipelineLoadExtract.lane (PipelineLoadWordBank.read z q) va).
Proof.
 intros O z W B.
 destruct (values t O) as [Code Off].
 destruct O as [Time [_ Path]]. pose proof (Path (S t) ltac:(lia)) as Ord.
 pose proof (prefix _ _ _ _ (S t) M ltac:(lia)) as P.
 destruct (ExLoadMux.frame _ _ _ _ (DutEdge.previous _ _ _ _ P)) as [g [H U]].
 destruct (PipelineLoadHeldWakeRead.result _ _ _ _ _ P Q W Ord) as [X [Y Z]].
 fold z in H,U,X,Y,Z,Code,Off.
 unfold PipelineLoadHeldExact.original. destruct W as [A D C J].
 rewrite (proj2 (Z.eqb_neq _ _) J),A,Y,Z,(PipelineLoadHeldLate.valid _ _ _ _ H U Q K Code B X).
 etransitivity;[symmetry;exact (PipelineLoadFlushData.aligned _ _ _ _ L E N0 Tr Arb K (PipelineLoadHeldWakeBus.source z q))|]. fold va op.
 unfold PipelineLoadRealign.position,PipelineLoadRealign.off. now rewrite Off.
Qed.
Definition remaining z r:=awake z r=false \/ PipelineLoadWordMux.device z r=true \/
 PipelineLoadWordMux.cached z r=true \/ state z r=9 \/ PipelineLoadHeldLate.early z r=true.
Definition check (m:nat) (r:Z):=forall t,origin s r t m -> let z:=fst(s t) in busy z r=false ->
 remaining z r ->
 PipelineLoadHeldExact.original z r=PipelineLoadExtract.extract op (PipelineLoadExtract.lane (PipelineLoadWordBank.read z r) va).
Theorem exact:state d q<>9 -> PipelineLoadWordMux.device d q=false ->
 (PipelineLoadBoundary.formatted env s j k q <-> check k q).
Proof.
 intros V D. eapply iff_trans;[exact (PipelineLoadHeldExact.exact _ _ _ _ L E N0 Tr Arb K Addr k b T V D)|].
 split;[intros F t O z B _;exact (F t O B)|].
 intros F t O z B. pose proof (F t O B) as Rest. fold z in Rest. unfold remaining in Rest.
 destruct (awake z q) eqn:A;[|apply Rest;tauto].
 destruct (PipelineLoadWordMux.device z q) eqn:Dev;[apply Rest;tauto|].
 destruct (PipelineLoadWordMux.cached z q) eqn:C;[apply Rest;tauto|].
 destruct (Z.eq_dec (state z q) 9) as [J|J];[apply Rest;tauto|].
 destruct (PipelineLoadHeldLate.early z q) eqn:R;[apply Rest;tauto|].
 exact (late t O (PipelineLoadHeldWakeRead.Mode z q A Dev C J) R).
Qed.
End Report.
End PipelineLoadHeldWakeFinal.
