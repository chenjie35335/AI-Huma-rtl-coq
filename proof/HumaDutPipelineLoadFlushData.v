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
From Huma Require Import HumaDutPipelineLoadSample HumaDutPipelineLoadFallback HumaDutPipelineLoadTake
 HumaDutPipelineLoadErase HumaDutPipelineLoadSelect HumaDutPipelineLoadRawPins HumaDutPipelineLoadWordBank
 HumaDutPipelineLoadPaReport HumaDutPipelineLoadPaStep HumaDutPipelineLoadPaSelect HumaDutPipelineStorePhysical
 HumaDutPipelineLoadDirect HumaDutPipelineLoadSlice HumaDutPipelineLoadGuarded HumaDutPipelineMemoryChecker
 HumaDutPipelineWriteIndex HumaDutPipelineWriteRsMux HumaDutNpcDeepLdIqLsuPriority HumaDutNpcDeepLdIqLsuDirect
 HumaDutExLoadQueue HumaDutLoadCore HumaDutLoadAddress HumaDutExLoadAgHistory HumaDutPipelineLoadPfFinal
 HumaDutStqDataReg HumaDutPipelineWriteDc HumaDutPtwNextRefFault HumaDutWalkNext.
From Huma Require Import HumaDutPipelineLoadNormalCache.
From Huma Require Import 
 HumaDutGprCommit HumaDutLoadDecode HumaDutLoadFetch 
 HumaDutPipelineLoadPorts HumaDutPipelineStoreMasks HumaDutEdgeRetire 
 HumaDutFaultData HumaDutPipelineStoreChecker HumaDutPipelineSv32Load 
 HumaDutPipelineFetchReport HumaDutPipelineWalk HumaDutPipelineDirect 
 HumaDutPtwNextLineRecords HumaDutKnownMismatch HumaDutCsrPathExact 
 HumaDutPipelineEpochScan HumaDutPipelinePulseCheck HumaDutPipelinePulseRetire 
 HumaDutPipelineWakeFind HumaDutPipelineEpochService HumaDutStqFastTypeQBPayload 
 HumaDutStqFastTypeQBPayloadAge HumaDutPipelinePulseEvidence HumaDutPipelinePulseFinal 
 HumaDutPipelineLoadValue HumaDutPipelineLoadWordRoute HumaDutPipelineLoadRaw 
 HumaDutPipelineLoadPhysical HumaDutPipelineLoadLane HumaDutExLoadResolve.
From Huma Require Import HumaDutLdEnable HumaDutCsrIrq HumaDutPipelineLoadFlushPorts HumaDutPipelineLoadFieldReference HumaDutPipelineLoadFieldMapped HumaDutPipelineLoadPfDemand HumaDutPipelineLoadPf HumaDutPipelinePulseFinal HumaDutPipelineLoadPfFinal.
From Huma Require Import HumaDutPipelineLoadNormal HumaDutPipelineLoadWord HumaDutPipelineLoadValue HumaDutPipelineLoadVirtual.
Module PipelineLoadFlushData.
Import PipelineLoadNormalCache WbRobRetained.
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

Let op:=LoadHistory.key x.
Let va:=PipelineLoadEffective.address env s j.
Lemma aligned z:PipelineLoadExtract.extract op
 (PipelineLoadExtract.lane (PipelineLoadRealign.position z va) va)=PipelineLoadExtract.extract op (z mod 2^32).
Proof.
 apply (PipelineLoadRealign.aligned _ _ _ K).
 all:pose proof (PipelineLoadFieldReference.effective _ _ _ _ L E N Tr Arb K) as V;
 fold st va in V;rewrite <-V.
 all:pose proof (proj1 (PipelineLoadFieldReference.safe _ _ _ _ L E N Tr Arb K)) as A;
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as Act;
 pose proof (PipelineLoadFieldReference.enabled _ _ _ _ L E N Tr Arb K) as Z;
 fold st in Z;unfold LoadDecode.enabled in Z;apply andb_true_iff in Z as [Acc _];
 apply andb_true_iff in Acc as [Acc _];
 assert (Instr:x=word st 209152) by
 (pose proof (LoadFetch.fetch _ _ _ _ L Act) as W;fold st i in W;rewrite Acc in W;
   unfold st,i in W;rewrite (PipelineStoreMasks.raw _ _ _ _ L E N) in W;exact (eq_sym W)).
 all: assert (B:LoadDecode.raw_size st=LoadHistory.bits op) by
 (unfold LoadDecode.raw_size,LoadDecode.size,LoadLogic.hit;rewrite LoadHistory.canonical,<-Instr;fold op;
 change (LoadHistory.loads op=true) in K;unfold LoadHistory.loads in K;rewrite !orb_true_iff,!Z.eqb_eq in K;
 clearbody op;destruct K as [<-|[<-|[<-|[<-| <-]]]];reflexivity).
 all:unfold FaultData.aligned in A;fold st in A;rewrite B in A;tauto.
Qed.
Lemma replay k b:ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 (PipelineLoadWrite.value env s j <-> PipelineLoadWord.writes env s j k (ExLoadAgIssue.slot (fst(s k)) b)).
Proof.
 intro T. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (PipelineLoadVirtual.route _ _ H (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) (PipelineLoadFieldReference.enabled _ _ _ _ L E N Tr Arb K)) as A.
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(destruct T;lia)) as P.
 unfold PipelineLoadWrite.value,PipelineLoadWord.writes,PipelineLoadWord.decoded,PipelineLoadExtract.lane.
 unfold st. fold i x. rewrite (PipelineLoadExtract.selection _ _ H _ K),(PipelineLoadLane.shift _ _ H),
  (PipelineLoadRaw.last _ _ _ _ _ _ L T),<-A,(PipelineLoadFieldReference.effective _ _ _ _ L E N Tr Arb K),
  (proj2 (PipelineLoadWordRoute.issued _ _ _ _ _ _ P (proj1 (proj2 T)))).
 split;intros Y Z; specialize (Y Z);[injection Y as X;exact (eq_sym X)|exact (f_equal (@Some BinNums.Z) (eq_sym Y))].
Qed.
Hypothesis Route:PipelineLoadPaRoute.supplied env s j.
Lemma pa k b:ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 PipelineLoadPaStep.result (fst(s k)) q=(1,PipelineStorePhysical.compose old i va).
Proof.
 intros T q.
 destruct (PipelineLoadPaRoute.issued _ _ _ _ L N
  Route) as (r&c&n&a&p&G&A&U&P&Z).
 destruct (PipelineLoadMatch.unique _ _ _ _ _ _ _ T G) as [<- <-].
 pose proof (prefix _ _ _ _ k L ltac:(destruct T;lia)) as R.
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ R (proj1 (proj2 T)))) as B.
 exact (eq_trans (PipelineLoadPaHistory.latest _ _ _ _ _ _ _ _ R B A P)
  (f_equal (fun y=>(1,y)) Z)).
Qed.
Theorem matches k b:ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 PipelineLoadFormat.boundary (fst(s k)) q -> PipelineLoadNormal.normal s k q ->
 PipelineLoadPhysicalData.matches env s j k q.
Proof.
 intros T q A (p & R & P). subst k.
 pose proof (prefix _ _ _ _ (S p) L ltac:(destruct T;lia)) as M.
 assert (Np:StqFastTypeQNoA.rv32im s (S p)) by (intros r m X;apply N0;destruct T;lia).
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ M (proj1 (proj2 T)))) as B.
 assert (W:ExLoadAgUpdate.stored (fst(s(S p))) q=LoadHistory.funct3 (LoadHistory.key x) mod 8).
 { destruct Route as (t&c&n&a&G&AG&U&_).
   destruct (PipelineLoadMatch.unique _ _ _ _ _ _ _ T G) as [<- <-].
   unfold q,x,i. rewrite (ExLoadAgHistory.propagated _ _ _ _ _ _ _ M B AG).
   rewrite (proj2 (ExLoadAgFinal.same_owner _ _ _ _ _ _ _ _ M (proj1 (proj2 T)) AG)) in U.
   rewrite <- U. reflexivity. }
 destruct (prior _ _ _ _ _ _ _ _ _ M B (proj1 (proj2 (proj2 (proj2 (proj2 P))))) (pa _ _ T) W K) as [Y Z].
 destruct (result _ _ _ _ _ _ _ M Np B P A K Y Z) as [D X].
 unfold PipelineLoadPhysicalData.matches,q. rewrite D. fold q. rewrite (proj1 P). exact X.
Qed.
Lemma observed_exact
 k b (T:ExLoadLast.final s j (ExLoadRetire.robno old i) k b):
 let d:=fst(s k) in let q:=ExLoadAgIssue.slot d b in
 PipelineLoadPhysicalData.matches env s j k q <->
 PipelineLoadReply.payload d q=PipelineLoadWord.decoded env s j k q.
Proof.
 intros d q. unfold PipelineLoadPhysicalData.matches. cbv zeta. fold d q op va.
 unfold PipelineLoadWord.decoded. fold i x op va.
 unfold q,d. rewrite (PipelineLoadFormat.source _ _ _ _ L k b T). unfold PipelineLoadFormat.selected.
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(pose proof(proj1 T);lia)) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [r H].
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ P (proj1(proj2 T)))) as B.
 fold d q. destruct (PipelineLoadWordMux.device d q) eqn:G.
 - destruct Route as (p&c&n&a&U&J&_&_&V&_).
   destruct (PipelinePulseFinal.unique _ _ _ _ _ _ _ T U) as [<- <-].
   pose proof (eq_trans (PipelineLoadPaVa.retained _ _ _ _ _ _ _ P B J) V) as Addr.
   unfold q,d in *. rewrite (PipelineLoadDevice.device _ _ _ H B G).
   assert (Y:PipelineLoadRealign.position (word (fst(s k)) 268370) (word (fst(s k)) (LdOwnerRead.ff (ExLoadAgIssue.slot (fst(s k)) b) 21))=
     PipelineLoadRealign.position (word (fst(s k)) 268370) va).
   { unfold PipelineLoadRealign.position,PipelineLoadRealign.off,va. rewrite <-Addr. unfold PipelineLoadPaVa.current.
     rewrite <- Znumtheory.Zmod_div_mod by (try lia;exists 1073741824;reflexivity). reflexivity. }
   rewrite Y. unfold op,va,x,i. rewrite aligned.
   rewrite Z.mod_small by exact (proj1 (PhysicalPc.get r _ H 268370 32 871 1107 ltac:(vm_compute;auto))).
   reflexivity.
 - unfold PipelineLoadPhysicalData.raw. cbv zeta.
   unfold q,d in *. rewrite (PipelineLoadWordMux.select _ _ _ H B),G.
   destruct (PipelineLoadWordMux.cached _ _);reflexivity.
Qed.
Lemma observed_word
 k b (T:ExLoadLast.final s j (ExLoadRetire.robno old i) k b):
 let d:=fst(s k) in let q:=ExLoadAgIssue.slot d b in
 PipelineLoadPhysicalData.matches env s j k q ->
 PipelineLoadReply.payload d q=PipelineLoadWord.decoded env s j k q.
Proof. exact (proj1 (observed_exact k b T)). Qed.
End Report.
End PipelineLoadFlushData.
