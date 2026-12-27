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
Module PipelineLoadPortReport.
Import PipelineLoadFinalSample.
Lemma coverage_fold env s k q t xs:
 generation env s k q -> (exists a,In a xs) ->
 (displaced env s k q \/ In t xs) ->
 (PipelineLoadFinalSample.coverage env s k q t xs <-> fold_right Z.lor 0 xs=t).
Proof.
 intros G [a A] Route. rewrite (PipelineLoadBits.criteria xs xs t ltac:(tauto)).
 split.
 - intros [One Many].
   destruct (existsb (fun b=>negb (b=?a)) xs) eqn:Diff.
   + apply existsb_exists in Diff as (b&B&Ne). rewrite negb_true_iff,Z.eqb_neq in Ne.
     destruct (Many G (ex_intro _ b (ex_intro _ a (conj B (conj A Ne))))) as [Good Supply].
     split.
     * intros y I. destruct (Z.eq_dec y t) as [->|D];[apply Z.lor_diag|exact (Good y I D)].
     * intros Missing. apply Supply;tauto.
   + assert (All:forall b,In b xs -> b=a).
     { intros b B. destruct (Z.eq_dec b a) as [E|E];[exact E|].
       exfalso. apply Bool.diff_true_false. rewrite <-Diff. symmetry. apply existsb_exists.
       exists b. rewrite negb_true_iff,Z.eqb_neq. auto. }
     apply (proj1 (uniform _ _ _ A All)). destruct Route as [D|T];[now rewrite <-(One D _ A All)|exact T].
 - intro Acc. split.
   + intros _ b B All. symmetry. exact (All _ (proj2 (uniform _ _ _ B All) Acc)).
   + intros _ _. destruct Acc as [Good Supply]. split;[intros y I _;exact (Good _ I)|auto].
Qed.
Import PipelineLoadFinalSample PipelineLoadFwdPlace.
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
Definition raw d l:=word d (id (PipelineLoadRawPins.port l)).
Definition merged d q:=fold_right Z.lor 0
 (map (fun r=>raw d (PipelineWriteDuplicate.index_of r)) (PipelineLoadLaunchSet.lanes d q)).
Definition fragment z:=PipelineLoadOffsetData.piece op (PipelineLoadExtract.lane z va).
Definition lower_lane k d q l r:=
 let i:=PipelineWriteDuplicate.index_of r in
 In r (PipelineLoadLaunchSet.lanes d q) /\
 (14<=i<l)%nat /\ PipelineWriteDcl.returned d q i /\
 PipelineLoadDirect.chosen d i=false /\ fragment (raw d i)<>fragment (raw d l) /\
 exists h,k=S(S h) /\ PipelineLoadPair.origin env s q h i l.
Definition lower_reply k d q l:=exists r,lower_lane k d q l r.
Lemma same_words (xs:list Z) z:(exists a,In a xs) -> (forall a,In a xs -> a=z) ->
 fold_right Z.lor 0 xs=z.
Proof.
 induction xs as [|a xs IH];intros P U;[destruct P as [v []]|].
 cbn [fold_right]. rewrite (U a (or_introl eq_refl)).
 destruct xs as [|b xs];[apply Z.lor_0_r|].
 rewrite IH;[apply Z.lor_diag|exists b;now left|intros v I;apply U;now right].
Qed.
Lemma eligible p b (Fin:ExLoadLast.final s j n (S p) b) (NZ:bitSlice x 7 12<>0):
 let d:=fst(s p) in let e:=fst(s(S p)) in let q:=ExLoadAgIssue.slot e b in
 NpcDeepLdKeep.state e q=9 -> forall l,PipelineEpochWinner.winner d q l ->
 forall r,In r (PipelineLoadLaunchSet.lanes d q) ->
 fragment (raw d (PipelineWriteDuplicate.index_of r))<>fragment (raw d l) ->
 lower_lane (S p) d q l r.
Proof.
 intros d e q V l Win r U Ne. pose proof Win as (Il&Sel&Ret&_).
 split;[exact U|].
 pose proof (WbRobRetained.prefix _ _ _ _ (S p) L ltac:(destruct Fin;lia)) as M.
 pose proof (PipelineLoadLaunchSet.exact_lanes _ _ _ _ _ M
   (PipelineLoadNormalPort.lane _ _ _ _ _ _ M (proj1 (proj2 Fin)) V)) as X.
 fold d e q in X.
 rewrite <-X in U. apply filter_In in U as [I T].
 destruct (PipelineWriteDuplicate.layout _ I) as [W [B C]].
 unfold NpcDeepLdIqLsuPriority.matches in T. rewrite B,C,andb_true_iff,Z.eqb_eq in T.
 destruct (PipelineLoadFlushIssued.available _ _ _ _ L E N0 Tr K (S p) b Fin NZ) as [Q [Sent _]].
 pose proof (proj2 (proj2 (proj2 (proj2 Ret)))) as Bank.
 destruct (PipelineWriteLaunch.launch _ _ _ _ _ _ M W (proj1 T) (proj2 T)) as [P|D].
 - pose proof (proj1 (NpcDeepLdWindow.powered _ _ _ _ _ M Q (proj1 (andb_prop _ _ Sent)))) as Pos.
   destruct p as [|h];[lia|].
   pose proof (PipelineLoadPending.prior _ _ _ _ M h q ltac:(lia) Q Sent V) as Hp.
   pose proof (StqFastTypeQNoA.plain _ _ _ _ L N0) as NA.
   pose proof (PipelineLoadPending.exclusive _ _ _ _ L NA h q ltac:(destruct Fin;lia)) as One.
   contradiction (no_wbd _ _ _ j h q (DutEdge.previous _ _ _ _ M) Q One Bank _ W P).
 - destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ M)) as [g H].
   pose proof (PipelineWriteDcl.decoded _ _ _ _ H W D) as Resp.
   destruct (PipelineEpochWinner.priority _ _ _ _ _ M Q V Bank) as (m&(Im&S0&_)&High).
   fold d e q in S0. destruct (PipelineLoadSelect.unique _ _ l m ltac:(lia) Sel S0).
   pose proof (High _ W Resp) as Bound.
   assert (Diff:PipelineWriteDuplicate.index_of r<>l) by (intro A;rewrite A in Ne;contradiction).
   split;[lia|]. split;[exact Resp|]. split;[exact (proj1 D)|].
   split;[exact Ne|].
   pose proof (proj1 (NpcDeepLdWindow.powered _ _ _ _ _ M Q (proj1 (andb_prop _ _ Sent)))) as Pos.
   destruct p as [|h];[lia|]. exists h. split;[reflexivity|].
   pose proof (StqFastTypeQNoA.plain _ _ _ _ L N0) as NA.
   exact (PipelineLoadPair.necessary init env s h q (PipelineWriteDuplicate.index_of r) l (DutEdge.previous _ _ _ _ M)
      ltac:(intros a c G;apply NA;destruct Fin;lia) Q ltac:(lia) Resp Win).
Qed.
Lemma lower p b (Fin:ExLoadLast.final s j n (S p) b) (NZ:bitSlice x 7 12<>0):
 let d:=fst(s p) in let e:=fst(s(S p)) in let q:=ExLoadAgIssue.slot e b in
 NpcDeepLdKeep.state e q=9 -> forall l,PipelineEpochWinner.winner d q l ->
 lower_reply (S p) d q l \/ fragment (merged d q)=fragment (raw d l).
Proof.
 intros d e q V l Win.
 pose proof (WbRobRetained.prefix _ _ _ _ (S p) L ltac:(destruct Fin;lia)) as M.
 pose proof (PipelineLoadNormalPort.lane _ _ _ _ _ _ M (proj1 (proj2 Fin)) V) as Present.
 pose proof (PipelineLoadLaunchSet.exact_lanes _ _ _ _ _ M Present) as X.
 fold d e q in X,Present. rewrite X in Present.
 set (f:=fun z=>PipelineLoadExtract.extract op (PipelineLoadExtract.lane z va)).
 destruct (existsb (fun z=>negb (z=?f (raw d l)))
   (map (fun r=>f (raw d (PipelineWriteDuplicate.index_of r))) (PipelineLoadLaunchSet.lanes d q))) eqn:Other.
 2:{ right. unfold fragment,merged. rewrite <-PipelineLoadMerge.equal,<-PipelineLoadMerge.aggregate,map_map.
     apply same_words.
     - destruct Present as [u U]. eexists. apply in_map. exact U.
     - intros a I. destruct (Z.eq_dec a (f (raw d l))) as [T|T];[exact T|].
       exfalso. apply Bool.diff_true_false. rewrite <-Other. symmetry. apply existsb_exists.
       exists a. rewrite negb_true_iff,Z.eqb_neq. auto. }
 apply existsb_exists in Other as (z&Z0&Ne). apply in_map_iff in Z0 as (r&<-&U).
 rewrite negb_true_iff,Z.eqb_neq in Ne. left. exists r.
 apply (eligible p b Fin NZ V l Win r U). intro Bad. apply Ne. apply PipelineLoadMerge.equal. exact Bad.
Qed.
Definition fragments d q:=map (fun r=>fragment (raw d (PipelineWriteDuplicate.index_of r)))
 (PipelineLoadLaunchSet.lanes d q).
Lemma aggregate d q:fragment (merged d q)=fold_right Z.lor 0 (fragments d q).
Proof.
 unfold merged,fragments. generalize (PipelineLoadLaunchSet.lanes d q).
 induction l as [|r rs IH];cbn [map fold_right].
 - unfold fragment,PipelineLoadExtract.lane. rewrite Z.shiftr_0_l.
   unfold PipelineLoadOffsetData.piece.
   destruct ((op=?3)||(op=?16387)),((op=?4099)||(op=?20483));reflexivity.
 - rewrite <-IH. unfold fragment,PipelineLoadExtract.lane.
   rewrite Z.shiftr_lor,PipelineLoadMerge.low by lia. unfold PipelineLoadOffsetData.piece.
   destruct ((op=?3)||(op=?16387)),((op=?4099)||(op=?20483));first [apply PipelineLoadMerge.slice|reflexivity].
Qed.
Lemma participates p q l (M:DutTrace.legal init env s (S p)):
 let d:=fst(s p) in PipelineEpochWinner.winner d q l ->
 PipelineLoadDirect.chosen d l=false -> In (fragment (raw d l)) (fragments d q).
Proof.
 intros d (I&_&Ret&_) Y.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ M)) as [g H].
 pose proof (PipelineLoadLaunchSet.returned _ _ _ _ H I Ret Y) as En.
 assert (W:In (PipelineLoadDirect.lane l) ExLoadQueue.lanes /\
   PipelineWriteDuplicate.index_of (PipelineLoadDirect.lane l)=l).
 { assert (Cases:l=14%nat \/ l=15%nat \/ l=16%nat \/ l=17%nat) by lia.
   destruct Cases as [->|[->|[->| ->]]];split;try reflexivity;repeat first [left;reflexivity|right]. }
 apply in_map_iff. exists (PipelineLoadDirect.lane l). split;[now rewrite (proj2 W)|].
 apply filter_In. split;[exact (proj1 W)|].
 unfold PipelineLoadLaunchSet.selected. rewrite (proj2 W). fold d in En. rewrite En.
 cbn [andb]. unfold PipelineLoadLaunchSet.slot.
 change (flag d (NpcDeepLdIqLsuHasData.selected l)=false) in Y. rewrite Y.
 apply Z.eqb_eq. exact (proj1 (proj2 (proj2 (proj2 Ret)))).
Qed.
Definition retry_gap k d q l:=
 PipelineLoadDirect.chosen d l=false /\ exists r,lower_lane k d q l r /\
 let i:=PipelineWriteDuplicate.index_of r in
 PipelineWriteFault.current d q i=false /\
 Z.lor (fragment (raw d i)) (fragment (raw d l))<>fragment (raw d l).
Definition lap_time k q:=(52<=k)%nat /\ ((59<=k)%nat \/ PipelineStoreRound.early s q k).
Lemma current_time k d q l r: d=fst(s(Nat.pred k)) -> lower_lane k d q l r ->
 PipelineWriteFault.current d q (PipelineWriteDuplicate.index_of r)=true -> lap_time k q.
Proof.
 intros D R. unfold lower_lane in R. cbv zeta in R. destruct R as (_&_&_&_&_&h&F&O). intro C. subst k d.
 unfold PipelineLoadPair.origin in O. cbn [Nat.pred] in C. match type of O with (if ?B then _ else _) => destruct B eqn:Tmp in O end;[|exact (False_rect _ (Bool.diff_true_false (eq_trans (eq_sym C) Tmp)))].
 destruct O as [(a&b&m&_&_&_&_&_&_&H)|(a&b&m&_&_&_&_&_&_&H)];exact H.
Qed.
Definition extra_check k d q l:=
 ~retry_gap k d q l /\
 forall r,lower_lane k d q l r ->
 let i:=PipelineWriteDuplicate.index_of r in
 (PipelineLoadDirect.chosen d l=true \/ lap_time k q /\ PipelineWriteFault.current d q i=true) ->
 Z.lor (fragment (raw d i)) (fragment (raw d l))=fragment (raw d l).
Lemma extra_exact k d q l (D0:d=fst(s(Nat.pred k))):extra_check k d q l <->
 (forall r,lower_lane k d q l r ->
   Z.lor (fragment (raw d (PipelineWriteDuplicate.index_of r))) (fragment (raw d l))=fragment (raw d l)).
Proof.
 unfold extra_check,retry_gap. cbv zeta. split.
 - intros [No Other] r R.
   destruct (PipelineLoadDirect.chosen d l) eqn:Y;[apply Other;auto|].
   destruct (PipelineWriteFault.current d q (PipelineWriteDuplicate.index_of r)) eqn:C.
   + apply Other;[exact R|right;split;[exact (current_time _ _ _ _ _ D0 R C)|exact C]].
   +
   destruct (Z.eq_dec (Z.lor (fragment (raw d (PipelineWriteDuplicate.index_of r))) (fragment (raw d l)))
      (fragment (raw d l))) as [A|A];[exact A|].
   exfalso. apply No. split;[reflexivity|]. exists r. exact (conj R (conj C A)).
 - intro H. split;[intros (_&r&R&_&Bad);exact (Bad (H r R))|intros r R _;exact (H r R)].
Qed.
Definition split_reply k d q l:=(16<=l)%nat /\
 exists r u,lower_lane k d q l r /\ lower_lane k d q l u /\
 fragment (raw d (PipelineWriteDuplicate.index_of r))<>
 fragment (raw d (PipelineWriteDuplicate.index_of u)).
Definition merge_case k q:=
 let d:=fst(s(Nat.pred k)) in forall l,PipelineEpochWinner.winner d q l ->
 let t:=fragment (raw d l) in
 extra_check k d q l /\
 (PipelineLoadDirect.chosen d l=true -> lower_reply k d q l ->
  ~In t (fragments d q) -> split_reply k d q l /\ forall bitno,Z.testbit t bitno=true ->
     exists z,In z (fragments d q) /\ Z.testbit z bitno=true).
Lemma merge_exact p b (Fin:ExLoadLast.final s j n (S p) b) (NZ:bitSlice x 7 12<>0):
 let d:=fst(s p) in let e:=fst(s(S p)) in let q:=ExLoadAgIssue.slot e b in
 NpcDeepLdKeep.state e q=9 -> generation env s (S p) q ->
 (cache_case env s j (S p) q <-> merge_case (S p) q).
Proof.
 intros d e q V G.
 pose proof (WbRobRetained.prefix _ _ _ _ (S p) L ltac:(destruct Fin;lia)) as M.
 pose proof (PipelineLoadNormalPort.lane _ _ _ _ _ _ M (proj1 (proj2 Fin)) V) as Present.
 pose proof (PipelineLoadLaunchSet.exact_lanes _ _ _ _ _ M Present) as X.
 fold d e q in X,Present. rewrite X in Present.
 assert (All:forall l,PipelineEpochWinner.winner d q l ->
   (coverage env s (S p) q (response_word env s j d l) (cache_values env s j d q) <->
    fragment (merged d q)=fragment (raw d l))).
 { intros l (W&Sel&_).
   assert (I:exists a,In a (cache_values env s j d q)).
   { destruct Present as [r U]. unfold cache_values. eexists. apply in_map. exact U. }
   assert (R:displaced env s (S p) q \/ In (response_word env s j d l) (cache_values env s j d q)).
   { destruct (launched _ _ _ _ L E N0 Tr p b K NZ M Fin V) as [D|(_&_&m&I0&S0&_&U)];[now left|right].
     cbn [Nat.pred] in S0. fold d e q in S0,U.
     destruct (PipelineLoadSelect.unique _ _ l m ltac:(lia) Sel S0).
     rewrite X in U. apply in_map_iff. exists (PipelineLoadDirect.lane l). split;[|exact U].
     assert (Cases:l=14%nat \/ l=15%nat \/ l=16%nat \/ l=17%nat) by lia.
     destruct Cases as [->|[->|[->| ->]]];reflexivity. }
   rewrite (coverage_fold _ _ _ _ _ _ G I R). unfold fragment,merged.
   rewrite <-PipelineLoadMerge.equal,<-PipelineLoadMerge.aggregate,map_map. reflexivity. }
 assert (Bits:forall l,PipelineEpochWinner.winner d q l ->
   (coverage env s (S p) q (response_word env s j d l) (cache_values env s j d q) <->
    PipelineLoadBits.accepts (fragments d q) (fragment (raw d l)))).
 { intros l W. rewrite (All _ W),aggregate. apply PipelineLoadBits.criteria. tauto. }
 unfold merge_case. cbn [Nat.pred]. fold d.
 split;intros H l W.
 - destruct (proj1 (Bits _ W) (H _ W)) as [Good Supply].
   split.
   2:{ intros _ [r R] Missing. split;[|exact (Supply Missing)].
       set (a:=fragment (raw d (PipelineWriteDuplicate.index_of r))).
       assert (I:In a (fragments d q)) by (apply in_map_iff;exists r;exact (conj eq_refl (proj1 R))).
       destruct (existsb (fun y=>negb (a=?y)) (fragments d q)) eqn:B.
       - apply existsb_exists in B as (y&J&Ne). rewrite negb_true_iff,Z.eqb_neq in Ne.
         apply in_map_iff in J as (u&<-&U).
         assert (Y:fragment (raw d (PipelineWriteDuplicate.index_of u))<>fragment (raw d l)).
         { intro Z. apply Missing. apply in_map_iff. exists u. auto. }
         pose proof (eligible p b Fin NZ V l W u U Y) as D.
         split;[|exists r,u;auto].
         pose proof (proj1 (proj2 R)) as A. pose proof (proj1 (proj2 D)) as C.
         assert (PipelineWriteDuplicate.index_of r<>PipelineWriteDuplicate.index_of u)
            by (intro J;unfold a in Ne;rewrite J in Ne;contradiction). lia.
       - exfalso. apply Missing. refine (proj2 (uniform _ a _ I _) (conj Good Supply)).
         intros y J. destruct (Z.eq_dec a y) as [Z|Z];[auto|].
         assert (existsb (fun y=>negb (a=?y)) (fragments d q)=true).
         { apply existsb_exists. exists y. rewrite negb_true_iff,Z.eqb_neq. auto. }
         congruence. }
   apply (proj2 (extra_exact (S p) d q l eq_refl)). intros r D. apply Good. apply in_map_iff. exists r. exact (conj eq_refl (proj1 D)).
 - destruct (H l W) as [Good Supply]. pose proof (proj1 (extra_exact (S p) d q l eq_refl) Good) as Clean. apply (proj2 (Bits _ W)).
   split.
   + intros y I. apply in_map_iff in I as (r&<-&R).
     destruct (Z.eq_dec (fragment (raw d (PipelineWriteDuplicate.index_of r))) (fragment (raw d l))) as [Eq|Ne].
     * rewrite Eq. apply Z.lor_diag.
     * exact (Clean r (eligible p b Fin NZ V l W r R Ne)).
   + intro Missing. destruct (PipelineLoadDirect.chosen d l) eqn:Y.
     * destruct (lower p b Fin NZ V l W) as [D|D].
       -- exact (proj2 (Supply eq_refl D Missing)).
       -- exact (proj2 (proj1 (Bits l W) (proj2 (All l W) D)) Missing).
     * contradiction (Missing (participates p q l M W Y)).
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
Lemma exact:aligned_return env s j <-> returned.
Proof.
 assert (Eq:forall k b,ExLoadLast.final s j n k b -> bitSlice x 7 12<>0 ->
   let q:=ExLoadAgIssue.slot (fst(s k)) b in
   (routed env s j k q <-> check k q)).
 { intros k b Fin NZ q.
   pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(destruct Fin;lia)) as M.
   destruct k as [|p];[pose proof (proj1 (proj1 (proj2 Fin))) as X;rewrite (ExLoadLast.reset_zero _ _ _ M) in X;discriminate|].
   set (d:=fst(s p)). set (e:=fst(s(S p))) in *.
   unfold check,routed. cbv zeta. cbn [Nat.pred]. fold d e q op va.
   destruct (Z.eqb_spec (NpcDeepLdKeep.state e q) 9) as [V|V]. 2:{ destruct (PipelineLoadWordMux.device e q) eqn:D;[reflexivity|]. exact (PipelineLoadHeldAutomatic.exact _ _ _ _ L E N0 Tr Arb K Addr (S p) b Fin V D). }
   destruct (flag d (PipelineWriteRows.bank true q)) eqn:Bank.
   { split;[intros H G;exact (proj1 (merge_exact p b Fin NZ V G) H)|]. intro New.
     assert (Given:generation env s (S p) q -> cache_case env s j (S p) q)
       by (intro G;exact (proj2 (merge_exact p b Fin NZ V G) (New G))).
     assert (Gen:displaced env s (S p) q -> generation env s (S p) q).
     { intros [(r&R&Y)|[G _]];[|exact G].
       pose proof (PipelineLoadLaunchSet.exact_lanes _ _ _ _ _ M
         (PipelineLoadNormalPort.lane _ _ _ _ _ _ M (proj1 (proj2 Fin)) V)) as X.
       cbn [Nat.pred] in R,Y. fold d e q in X,R,Y. rewrite R in X.
       assert (U:In r (NpcDeepLdIqLsuPriority.inputs e q)) by (rewrite X;now left).
       apply filter_In in U as [J T].
       destruct (PipelineWriteDuplicate.layout _ J) as [W [B C]].
       unfold NpcDeepLdIqLsuPriority.matches in T. rewrite B,C,andb_true_iff,Z.eqb_eq in T.
       destruct (PipelineWriteLaunch.launch _ _ _ _ _ _ M W (proj1 T) (proj2 T)) as [P|[Z _]].
       2:{ change (PipelineLoadDirect.chosen d (PipelineWriteDuplicate.index_of r)=false) in Z. congruence. }
       destruct (PipelineLoadFlushIssued.available _ _ _ _ L E N0 Tr K (S p) b Fin NZ) as [Q [Sent _]].
       pose proof (proj1 (NpcDeepLdWindow.powered _ _ _ _ _ M Q (proj1 (andb_prop _ _ Sent)))) as Pos.
       destruct p as [|h];[lia|].
       pose proof (PipelineLoadPending.prior _ _ _ _ M h q ltac:(lia) Q Sent V) as Hp.
       pose proof (StqFastTypeQNoA.plain _ _ _ _ L N0) as NA.
       pose proof (PipelineLoadPending.exclusive _ _ _ _ L NA h q ltac:(destruct Fin;lia)) as One.
       contradiction (no_wbd _ _ _ j h q (DutEdge.previous _ _ _ _ M) Q One Bank _ W P). }
     pose proof (cache_exact _ _ _ _ L E N0 Tr p b K NZ M Fin V Bank) as Eq0.
     apply (proj2 Eq0). split.
     - intro D. exact (proj1 (proj1 Eq0 (Given (Gen D))) D).
     - intro G. exact (proj2 (proj1 Eq0 (Given G)) G). }
   assert (S0:exists r,PipelineLoadLaunchSet.lanes d q=[r] /\
      PipelineLoadDirect.chosen d (PipelineWriteDuplicate.index_of r)=true).
   { destruct (launched _ _ _ _ L E N0 Tr p b K NZ M Fin V) as [[S0|[_ (l&(_&_&(_&_&_&_&B)&_)&_)]]|[_ [C _]]].
     - exact S0.
     - exfalso. apply Bool.diff_true_false. exact (eq_trans (eq_sym B) Bank).
     - pose proof (proj1 (andb_prop _ _ C)) as B.
       pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ M (proj1 (proj2 Fin)))) as Q.
       rewrite (proj2 (PipelineWriteMixed.aligned q Q)) in Bank.
       exfalso. apply Bool.diff_true_false. exact (eq_trans (eq_sym B) Bank). }
   destruct S0 as (r&R&Y).
   pose proof (PipelineLoadFwdFinal.single _ _ _ _ L E N0 Tr Arb K Addr p b Fin NZ V r R Y) as Port.
   fold e q va op in Port. unfold multiple,coverage. rewrite Port.
   split;[auto|]. intros _. split.
   - intros _ a [<-|[]] _. reflexivity.
   - intros _ (a&c&[<-|[]]&[<-|[]]&Bad). contradiction. }
 split;intros D NZ k b F;[apply (proj1 (Eq k b F NZ))|apply (proj2 (Eq k b F NZ))];exact (D NZ k b F).
Qed.
Lemma aligned:observed_return env s j <-> returned.
Proof. exact (iff_trans (PipelineLoadFinalSample.aligned _ _ _ _ L E N0 Tr Arb K Addr) exact). Qed.
Lemma combined:PipelineLoadDeliveryExact.delivered env s j <-> returned.
Proof. exact (iff_trans (PipelineLoadFinalSample.combined _ _ _ _ L E N0 Tr Arb K Addr) exact). Qed.
End Report.
End PipelineLoadPortReport.
