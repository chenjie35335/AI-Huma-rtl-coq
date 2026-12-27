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
Module PipelineLoadDeliveryExact.
Import PipelineLoadBoundary PipelineLoadNormalCache Bus.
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
Let va:=PipelineLoadEffective.address env s j.
Let op:=LoadHistory.key x.
Let n:=ExLoadRetire.robno old i.
Definition sample_at k q:=
 let d:=fst(s k) in
 if PipelineLoadWordMux.device d q then
  word d 268370=PipelineLoadExtract.extract op (PipelineLoadExtract.lane
    (PipelineLoadRealign.position (word d 268370) (word d (LdOwnerRead.ff q 21))) va)
 else sample env s j k q.
Definition delivered:=bitSlice x 7 12<>0 -> exists k b,ExLoadLast.final s j n k b /\
 sample_at k (ExLoadAgIssue.slot (fst(s k)) b).
Lemma direct:PipelineLoadOffsetHit.direct env s j -> delivered.
Proof.
 intros U NZ. destruct (PipelineLoadPfFinal.by_opcode _ _ _ _ L E N Tr (StqFastTypeStore.load_opcode _ K)) as (k&b&T).
 exists k,b. split;[exact T|]. specialize (U NZ k b T).
 unfold sample_at;cbv zeta. destruct (PipelineLoadWordMux.device _ _) eqn:D.
 - pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(destruct T;lia)) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [r H].
   pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ P (proj1(proj2 T)))) as B.
   pose proof (PipelineLoadDevicePort.active _ _ _ H B D). destruct U as [V _]. congruence.
 - exact (PipelineLoadOffsetHit.sample _ _ _ _ L E N Tr K k b T U).
Qed.
(* PA retention is independent of whether several payloads arrived. *)
Lemma retained_offset p b:ExLoadLast.final s j n (S p) b ->
 let q:=ExLoadAgIssue.slot (fst(s(S p))) b in
 PipelineLoadField.address env s j ->
 PipelineLoadWordMux.cached (fst(s p)) q=true ->
 PipelineLoadPaSelect.hit (fst(s p)) q=false ->
 word (fst(s p)) (LdOwnerRead.ff q 9) mod 4=va mod 4.
Proof.
 intros T q Addr Cache Miss.
 pose proof (WbRobRetained.prefix _ _ _ _ (S p) L ltac:(destruct T;lia)) as M.
 assert (Np:StqFastTypeQNoA.rv32im s (S p)) by (intros r m X;apply N;destruct T;lia).
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ M (proj1 (proj2 T)))) as B.
 pose proof (PipelineLoadField.source _ _ _ _ L E N Tr K _ _ T) as Contract.
 pose proof (proj1 (ExLoadAgFinal.retire _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L)
   ltac:(destruct T;lia) (proj1 (Slots.on_trace _ _ _ _ L)) K Contract)) as PA.
 unfold PipelineLoadField.address in Addr.
 rewrite (proj1 (ExLoadFields.on_trace _ _ _ _ _ (DutEdge.previous _ _ _ _ L)
   (proj1 (Slots.on_trace _ _ _ _ L)))),PA,(PipelineLoadFieldReference.address _ _ _ _ L E N Tr Arb K) in Addr.
 destruct Contract as (k&c&u&a&G&_&AG&U).
 destruct (PipelineLoadMatch.unique _ _ _ _ _ _ _ T G) as [<- <-].

 assert (J:(0<p)%nat) by (destruct AG as [_ [X [Y _]]];lia).
 pose proof (PipelineLoadOffsetData.accepted _ _ _ _ _ M Np J B Cache) as No.
 destruct AG as [Alloc [Time [Age _]]]. apply LdOwnerHistory.most_recent in Alloc as (_&_&D).
 change (snd (PipelineLoadPaStep.result (fst(s(S p))) q)=PipelineStorePhysical.compose old i va) in Addr.
 unfold q in Addr. rewrite (PipelineLoadPaHistory.stable _ _ _ _ _ M B),(D p ltac:(lia)) in Addr. fold q in Addr,No. rewrite
   Miss,No in Addr.
 assert (Z:word (fst(s p)) (LdOwnerRead.ff q 9) mod 4=va mod 4).
 { change (word (fst(s p)) (LdOwnerRead.ff q 9) mod 2^32=PipelineStorePhysical.compose old i va) in Addr.
   rewrite <-(PipelineLoadNormalCache.offset old i va),<-Addr,PipelineLoadNormalCache.low. reflexivity. }
 exact Z.
Qed.
Lemma normal k b:ExLoadLast.final s j n k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 PipelineLoadField.address env s j ->
 PipelineLoadFormat.boundary (fst(s k)) q -> PipelineLoadNormal.normal s k q ->
 PipelineLoadPhysicalData.matches env s j k q.
Proof.
 intros T q Addr A (p&R&P). subst k.
 pose proof (WbRobRetained.prefix _ _ _ _ (S p) L ltac:(destruct T;lia)) as M.
 assert (Np:StqFastTypeQNoA.rv32im s (S p)) by (intros r m X;apply N;destruct T;lia).
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ M (proj1 (proj2 T)))) as B.
 pose proof (proj1 (proj2 (proj2 (proj2 P)))) as Cache.
 pose proof (retained_offset p b T Addr Cache (proj1 (proj2 (proj2 (proj2 (proj2 P)))))) as Z.
 pose proof (PipelineLoadOffsetHit.previous _ _ _ _ L E N Tr K p b T Cache) as Y.
 destruct (result _ _ _ _ _ _ _ M Np B P A K Y Z) as [Device X].
 unfold PipelineLoadPhysicalData.matches,q. rewrite Device. fold q. rewrite (proj1 P). exact X.
Qed.
Lemma local k b (T:ExLoadLast.final s j n k b) (NZ:bitSlice x 7 12<>0):
 let d:=fst(s k) in let q:=ExLoadAgIssue.slot d b in
 (ExLoadReplay.read s j i=PipelineLoadWord.decoded env s j k q <->
 if PipelineLoadWordMux.device d q then
  word d 268370=PipelineLoadExtract.extract op (PipelineLoadExtract.lane
    (PipelineLoadRealign.position (word d 268370) (word d (LdOwnerRead.ff q 21))) va)
 else if collision d q then merged d (Prf.preg old i)=
    PipelineLoadExtract.extract op (PipelineLoadExtract.lane (PipelineLoadPhysicalData.raw d q) va)
 else formatted env s j k q).
Proof.
 intros d q. pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(destruct T;lia)) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [r H].
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ P (proj1(proj2 T)))) as B.
 assert (U:collision d q=false -> ExLoadReplay.read s j i=PipelineLoadFormat.selected d q).
 { intro C. exact (eq_trans (PipelineLoadFlushReply.read _ _ _ _ L E N0 Tr K k b T NZ
     (PipelineLoadFlushReply.localize _ _ _ _ L E N0 Tr K k b T NZ (clear _ _ C)))
    (PipelineLoadFormat.source _ _ _ _ L k b T)). }
 unfold PipelineLoadWord.decoded. fold i x op va d q.
 destruct (PipelineLoadWordMux.device d q) eqn:G.
 - pose proof (PipelineLoadDevicePort.active _ _ _ H B G) as St.
   rewrite (U ltac:(unfold collision,q,d;rewrite St;reflexivity)).
   unfold PipelineLoadFormat.selected. rewrite G. unfold q,d in *.
   rewrite (PipelineLoadDevice.device _ _ _ H B G). reflexivity.
 - destruct (collision d q) eqn:C.
   + unfold q,d in *. unfold i.
     rewrite (PipelineLoadFlushReply.merged _ _ _ _ L E N0 Tr K k b T NZ),
       (PipelineLoadWordMux.select _ _ _ H B),G.
     unfold PipelineLoadPhysicalData.raw;cbv zeta.
     destruct (PipelineLoadWordMux.cached _ _);reflexivity.
   + rewrite (U eq_refl),format. unfold PipelineLoadFormat.selected,PipelineLoadPhysicalData.matches;cbv zeta.
     fold d q. rewrite G. unfold q,d in *.
     rewrite (PipelineLoadWordMux.select _ _ _ H B),G.
     unfold PipelineLoadPhysicalData.raw;cbv zeta.
     destruct (PipelineLoadWordMux.cached _ _);reflexivity.
Qed.
Lemma necessary:PipelineLoadWrite.value env s j -> delivered.
Proof.
 intros V NZ.
 destruct (PipelineLoadPfFinal.by_opcode _ _ _ _ L E N Tr (StqFastTypeStore.load_opcode _ K)) as (k&b&T).
 exists k,b. split;[exact T|]. unfold sample_at;cbv zeta.
 pose proof (proj1 (local _ _ T NZ)
    (proj1 (PipelineLoadFlushData.replay _ _ _ _ L E N0 Tr Arb K k b T) V NZ)) as M.
 destruct (PipelineLoadWordMux.device _ _);[exact M|].
 right;cbv zeta. destruct (collision _ _);[exact M|now right].
Qed.
Lemma sufficient:PipelineLoadField.address env s j -> delivered -> PipelineLoadWrite.value env s j.
Proof.
 intros Addr D NZ. destruct (D NZ) as (k&b&T&S0).
 apply (proj2 (PipelineLoadFlushData.replay _ _ _ _ L E N0 Tr Arb K k b T));[|exact NZ].
 intros _. apply (proj2 (local _ _ T NZ)).
 unfold sample_at in S0;cbv zeta in S0.
 destruct (PipelineLoadWordMux.device _ _);[exact S0|].
 destruct S0 as [Fresh|S0].
 - destruct (PipelineLoadNormalSingle.normal _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ k L ltac:(destruct T;lia))
       (proj1(proj2 T)) Fresh) as [B W].
   destruct (collision _ _) eqn:C.
   + unfold collision in C. rewrite andb_true_iff,Z.eqb_eq,PipelinePulseCheck.conflict_spec in C.
     exfalso. exact (B (proj1 C) (proj2 C)).
   + apply (proj2 (format _ _ _ _ _)). exact (normal _ _ T Addr B W).
 - cbv zeta in S0. destruct (collision _ _) eqn:C;[exact S0|].
   destruct S0 as [W|W];[|exact W]. apply (proj2 (format _ _ _ _ _)).
   exact (normal _ _ T Addr (clear _ _ C) W).
Qed.
End Report.
End PipelineLoadDeliveryExact.
