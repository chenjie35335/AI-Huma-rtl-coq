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
From Huma Require Import HumaDutPipelineLoadHeldAcross HumaDutPipelineLoadHeldPriority.
Module PipelineLoadHeldReduced.
Import PipelineLoadHeldPriority.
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
Definition datum z l:=PipelineLoadExtract.extract op
 (PipelineLoadExtract.lane (word z (id (PipelineLoadRawPins.port l))) va).
Definition duplicate z e r:=forall l,head e r l -> PipelineWriteLaunch.dcl z r l ->
 forall m,(14<=m<18)%nat -> PipelineLoadSelect.selected z r m -> l<>m -> datum z l=datum z m.
Lemma cache p l:origin s q (S p) k -> state (fst(s(S p))) q=9 ->
 head (fst(s(S p))) q l -> PipelineWriteLaunch.dcl (fst(s p)) q l ->
 (PipelineLoadBoundary.formatted env s j (S p) q <->
 forall m,(14<=m<18)%nat -> PipelineLoadSelect.selected (fst(s p)) q m -> l<>m -> datum (fst(s p)) l=datum (fst(s p)) m).
Proof.
 intros O V Head Dcl.
 pose proof (prefix _ _ _ _ (S p) M ltac:(destruct O as [Time _];lia)) as P.
 assert (Np0:StqFastTypeQNoA.rv32im s (S p)) by (intros a c Y;apply Np;destruct O as [Time _];lia).
 pose proof (PipelineLoadNormalPort.cache _ _ _ _ _ P Q V (proj1 (proj2 (proj2 Dcl)))) as Cache.
 pose proof (proj1 (proj2 O)) as NotOrd.
 assert (Pos:(0<p)%nat).
 { assert (Sent:NpcDeepLdAg.sent (fst(s(S p))) q=true) by
    (apply PipelineLoadEntryPf.sent_group;unfold PipelineLoadEntry.buffered;auto).
   pose proof (proj1 (NpcDeepLdWindow.powered _ _ _ _ _ P Q (proj1 (andb_prop _ _ Sent)))). lia. }
 destruct (PipelineLoadHeldAcross.values _ _ _ _ L E N0 Tr Arb K Addr k b T p O V Pos Cache) as [Code Off].
 change (ExLoadAgUpdate.stored (fst(s p)) q=LoadHistory.funct3 op) in Code.
 change (word (fst(s p)) (LdOwnerRead.ff q 9) mod 4=va mod 4) in Off.
 destruct (launch _ _ _ _ _ _ P Head) as [I [Eq _]].
 destruct (PipelineLoadOffsetData.read _ _ _ _ _ P Np0 Q V Cache) as [Dev Raw].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ P)) as [g H].
 destruct (PipelineLoadSelect.match_slot _ _ _ H Q (proj1 (andb_prop _ _ Cache))) as (m&J&Sel&Z).
 assert (Y:PipelineLoadDirect.chosen (fst(s p)) l=false) by exact (proj1 Dcl).
 pose proof (proj1 (proj2 Dcl)) as X.
 rewrite PipelineLoadBoundary.format. unfold PipelineLoadPhysicalData.matches. cbv zeta.
 rewrite Dev,V,Eq,Raw,Z,(PipelineLoadDirect.value _ _ _ _ _ op P I K).
 2:{ unfold PipelineLoadDirect.field,PipelineLoadDirect.address. now rewrite Y,X. }
 unfold PipelineLoadDirect.shifted,PipelineLoadDirect.address. rewrite Y,X.
 assert (Shift:PipelineLoadExtract.lane (word (fst(s p)) (id (PipelineLoadRawPins.port l))) (word (fst(s p)) (LdOwnerRead.ff q 9))=
   PipelineLoadExtract.lane (word (fst(s p)) (id (PipelineLoadRawPins.port l))) va).
 { unfold PipelineLoadExtract.lane. rewrite !PipelineLoadRealign.offset. unfold PipelineLoadRealign.off. now rewrite Off. }
 rewrite Shift.
 split.
 - intros R m' I' Sel' _. destruct (PipelineLoadSelect.unique _ _ m m' ltac:(lia) Sel Sel'). exact R.
 - intro R. destruct (Nat.eq_dec l m) as [->|Ne];[reflexivity|exact (R _ J Sel Ne)].
Qed.
Lemma direct p:origin s q (S p) k -> PipelineLoadHeldEntry.direct (fst(s(S p))) q ->
 (PipelineLoadBoundary.formatted env s j (S p) q <-> duplicate (fst(s p)) (fst(s(S p))) q).
Proof.
 intros O [_ [V [_ [r R]]]].
 pose proof (prefix _ _ _ _ (S p) M ltac:(destruct O as [Time _];lia)) as P.
 assert (Np0:StqFastTypeQNoA.rv32im s (S p)) by (intros a c Y;apply Np;destruct O as [Time _];lia).
 split.
 - intros A l H Dcl. exact (proj1 (cache p l O V H Dcl) A).
 - intro A.
   assert (Head:exists l,head (fst(s(S p))) q l).
   { destruct (NpcDeepLdIqLsuPriority.inputs (fst(s(S p))) q) as [|a tail] eqn:List;[contradiction|].
     exists (PipelineWriteDuplicate.index_of a),a,tail. auto. }
   destruct Head as [l Head]. destruct (launch _ _ _ _ _ _ P Head) as [I [_ [W|Dcl]]].
   2:{ exact (proj2 (cache p l O V Head Dcl) (A l Head Dcl)). }
   assert (Sent:NpcDeepLdAg.sent (fst(s(S p))) q=true) by
    (apply PipelineLoadEntryPf.sent_group;unfold PipelineLoadEntry.buffered;auto).
   pose proof (proj1 (NpcDeepLdWindow.powered _ _ _ _ _ P Q (proj1 (andb_prop _ _ Sent)))) as Pos.
   pose proof (proj2 (PipelineLoadHeldWindow.stable _ _ _ _ _ _ M Np Q O PF)) as F.
   pose proof O as [Time [_ Path]]. pose proof (Path (S(S p)) ltac:(lia)) as Ord.
   pose proof (prefix _ _ _ _ (S(S p)) M ltac:(lia)) as P2.
   pose proof (NpcDeepLdIqLsuBack.fresh _ _ _ _ _ P2 (StqFastTypeQNoA.plain _ _ _ _ P2 ltac:(intros y c J;apply Np;lia)) Q (sent _ _ Ord)) as Fresh.
   pose proof (proj1 (NpcDeepLdIqLsuFault.step _ _ _ _ _ P2 Q Fresh F)) as F0.
   destruct (PipelineLoadHeldWakeFinal.values _ _ _ _ L E N0 Tr Arb K Addr k b T (S p) O) as [Code Off].
   destruct (Frame.at_edge _ _ _ _ P) as [g H].
   pose proof (proj1 (PipelineLoadTake.inactive _ _ _ H Q (PipelineLoadNoTake.inactive _ _ _ _ _ P Q V))) as Dev.
   rewrite PipelineLoadBoundary.format. unfold PipelineLoadPhysicalData.matches. cbv zeta. rewrite Dev,V.
   destruct p as [|h];[lia|].
   exact (bypass _ _ _ h q l op va P Np0 Q Sent V F0 Head W K Code Off
    (PipelineLoadFlushData.aligned _ _ _ _ L E N0 Tr Arb K)).
Qed.
Definition check m r:=forall t,origin s r t m ->
 (PipelineLoadWordMux.device (fst(s t)) r=true -> PipelineLoadBoundary.formatted env s j t r) /\
 (PipelineLoadHeldEntry.direct (fst(s t)) r -> duplicate (fst(s (Nat.pred t))) (fst(s t)) r).
Theorem exact:state d q<>9 -> PipelineLoadWordMux.device d q=false ->
 (PipelineLoadBoundary.formatted env s j k q <-> check k q).
Proof.
 intros V D. eapply iff_trans;[exact (PipelineLoadHeldEntry.exact _ _ _ _ L E N0 Tr Arb K Addr k b T V D)|].
 split.
 - intros F t O. split;[intro A;exact (F t O (or_introl A))|].
   intro R. destruct t as [|p];[destruct O as [Time _];lia|].
   exact (proj1 (direct p O R) (F _ O (or_intror R))).
 - intros F t O z [A|R];[exact (proj1 (F t O) A)|].
   destruct t as [|p];[destruct O as [Time _];lia|].
   exact (proj2 (direct p O R) (proj2 (F _ O) R)).
Qed.
End Report. End PipelineLoadHeldReduced.
