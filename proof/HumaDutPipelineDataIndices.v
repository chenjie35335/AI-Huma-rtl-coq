From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrEvent
  HumaDutCsrSlots0 HumaDutCsrExact HumaDutCsrAlias HumaDutCsrReadonly
  HumaDutCsrWrite HumaDutCsrIrq HumaDutCsrStep HumaDutEdge.
Import CsrRoute PhysicalEvent.
From Huma Require Import HumaDutCsr HumaDutCsrCommands HumaDutLoadCore HumaDutLoadDecode
  HumaDutCsrSlots1 HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4.
Import LoadLogic CsrCommands.
From Huma Require Import HumaDutBankRef HumaDutBankPins HumaDutEdgeRetire.
Import BankRef BankPins CsrWrite.
From Huma Require Import HumaDutBankDut HumaDutCsrPrecise HumaCsrBank HumaCsr.
Import PhysicalCsr.
Local Open Scope Z_scope.
From Huma Require Import HumaDutBankStep HumaDutCsrRead HumaDutCsrPins HumaDutLoadHistory
  HumaDutLoadFetch HumaDutRobFlags HumaDutReadRoute.
From Huma Require HumaEmbed.
From Huma Require Import HumaDutBankRead HumaDutTrapLogic HumaDutTrapAgreement HumaDutTrapPriority
  HumaDutTrapCases HumaDutLdEnable HumaDutInterrupt HumaDutRetire.
From Huma Require Import HumaDutGrant HumaDutSqNormal HumaDutSeqTotal HumaDutUpstream
  HumaDutChecker HumaDutPriority HumaDutLdStep HumaDutRobWrite HumaDutWalkTrace
  HumaDutFence HumaDutSafety.
From Huma Require Import HumaDutIrqFront HumaDutFetchValid HumaDutTransactions
  HumaDutWalkBank0 HumaDutWalkBank1 HumaDutWalkBank2 HumaDutReadTrace HumaDutTrapEffects.
From Huma Require Import HumaDutRetirement HumaDutModeStep HumaDutModePolicy HumaDutNoWrite HumaDutRedirectStep HumaDutDirectTrap HumaDutIrqPolicy.
From Huma Require Import HumaDutPc HumaDutModeRef HumaDutModeEvent HumaDutModeDut
  HumaDutIrqTarget HumaDutIrqVector HumaDutIrqExact HumaDutIrqSources HumaDutWbBase.
From Huma Require Import HumaDutCsrCause.
From Huma Require Import HumaDutCauseRef.
From Huma Require Import HumaDutCauseStep HumaDutIrqTval.
From Huma Require Import HumaDutIrqHold HumaDutIrqBits HumaDutIrqPack HumaDutIrqCapture HumaDutInput.
From Huma Require Import HumaDutIrqAllow HumaDutModeTrace HumaDutIrqWinner HumaDutIrqWindow HumaDutReclaim.
From Huma Require Import HumaDutStatusBits HumaCsrChecker.
Import StatusBits.
Local Open Scope Z_scope.
From Huma Require Import HumaDutStatusData.
Import StatusData.
From Huma Require Import HumaDutStatusGate.
From Huma Require Import HumaDutPipelineTrapBank HumaDutPipelineTrapFields HumaDutModeNextRef HumaDutModeNextTrap HumaDutStatusRef HumaDutStatusDut HumaDutCsrNormalStatus.
From Huma Require Import HumaDutPipelineTrapStatus HumaDutPipelineTrapEvent HumaDutPipelineTrapTarget HumaDutTrapNextAdmits
 HumaDutTrapNextEpc HumaDutTrapNextReplay HumaDutPipelineSeipPassive HumaDutCsrPathExact HumaDutModeNextCause
 HumaDutFrontRetired HumaDutFrontTranslation HumaDutRefinement HumaDutWalkNextMode HumaDutFenceNextFetch
 HumaDutMatchRobPath HumaDutStqFastTypeQNoA HumaDutSequential HumaDutCsrNormalPins.
From Huma Require Import HumaDutPipelineTrapCheck HumaDutPipelineTrapCause
 HumaDutPipelineTrapFault HumaDutPipelineIrqAdmits HumaDutTrapLogic HumaDutTrapCases.
From Huma Require Import HumaDutPipelineTrapDetail.
From Huma Require Import HumaDutPipelineTrapDecision HumaDutKnownMismatch HumaDutPipelineTrapValue HumaDutFtqPcRead HumaDutEpcStep.
From Huma Require Import HumaDutPipelineTrapSimple HumaDutPipelineDataEffective
 HumaDutPipelineEcallExclude HumaDutPipelineTrapAddress HumaDutPipelineTrapFault
 HumaDutLoadDecode HumaDutEdgeRetire HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutPipelineTrapReport HumaDutPipelineDataCause HumaDutPipelineEcallCause
 HumaDutPipelineTrapOrigin HumaDutPipelineTrapDecode HumaDutPipelineFetchReport HumaDutPipelineZicsrPermit
 HumaDutPipelineAccess HumaDutPipelineSv32Store HumaDutPipelineSv32Load HumaDutGprOrigin HumaDutGprOriginMatch
 HumaDutLoadHistory HumaDutStqProtocol HumaDutFaultFetch HumaDutPipelineTrapFence.
From Huma Require Import HumaDutPipelineTrapIllegal.
From Huma Require Import HumaDutPipelineTrapBefore HumaDutPipelineWalkReport HumaDutPipelineWalkRequest
 HumaDutPipelineFetchFault HumaDutPipelineFetchExact HumaDutPipelineDataExact HumaDutPipelineTrapDecode
 HumaDutPtwNextLineRecords HumaDutLdOther HumaDutLdClass HumaDutPipelineSv32Load HumaDutPipelineSv32Store HumaDutStqStaMode.
From Huma Require Import HumaDutPipelineTrapStepPulse HumaDutPipelineTrapRecords HumaDutWalkNext
 HumaDutWalkNextPa HumaDutPtwNextRefFault HumaDutFetchValid.
From Huma Require Import HumaDutPipelineTrapBackReduced HumaDutPipelineTrapStepRecords HumaDutPipelineTrapStepFault.
From Huma Require Import HumaDutPipelineSyncGap HumaDutPipelineIllegalGap HumaDutPipelineIllegalCause
 HumaDutPipelineTrapStepPage HumaDutPipelineTrapDiag HumaDutPipelineFetchBypass.
From Huma Require Import HumaDutPipelineDrobNonzero HumaDutPipelineDportNonzero
 HumaDutPtwNextDrobHistory HumaDutPtwNextDport HumaDutPtwNextAligned HumaDutPtwNextObserved
 HumaDutPipelineFetchPage HumaDutPipelineSyncFetch HumaDutPipelineMajorRetired HumaDutRetire
 HumaDutMatchPath HumaDutPtwNextRefFault HumaDutPtwNextLineRecords HumaDutPipelineClosure.
From Huma Require Import HumaDutPipelineDataPacket HumaDutPipelineFetchAllTail HumaDutPipelineFetchResponse
 HumaDutPipelineDrobTag HumaDutPipelineDrobPf HumaDutPipelineDrobPort HumaDutPipelineFetchValidBits.
From Huma Require Import HumaDutReadZero HumaDutPipelineSyncPf.
From Huma Require Import HumaDutPipelineSyncPacket HumaDutPipelineVpnChild HumaDutPipelineFetchVpn.
From Huma Require Import HumaDutPipelineFetchRoot HumaDutPipelineFetchReport HumaDutPtwNextRefResult HumaDutPtwNextRefFault.
From Huma Require Import HumaDutPipelineFetchGap HumaDutPtwDataFlags HumaDutPtwDataPermit.
From Coq Require Import btauto.Btauto.
From Huma Require Import HumaDutPipelineDataGap HumaDutPtwNextObserved HumaDutPtwNextAligned HumaDutPtwNextEdge.
From Huma Require Import HumaDutPipelineDataRoot HumaDutPipelineDataBypass HumaDutPipelineDataBypassSignals
 HumaDutPipelineDataCached HumaDutPipelineDataMatch HumaDutPipelineDrobAge HumaDutNpcDeepStaTlbRoute
 HumaDutNpcDeepStaTlbPins HumaDutNpcDeepStaTlbLane HumaDutPipelineStoreWalkVa HumaDutPipelineDrobLoadVpn
 HumaDutNpcDeepLoadTlbRecord HumaDutNpcDeepStaTlbRecord HumaDutPtwNextDrob.
From Huma Require Import HumaDutWalkNextBarePhase.
Module PipelineDataIndices.
Import PipelineDataCached.
Definition port u:=ReadZero.id (PtwDport.result (chan u)).
Lemma sent st q u:(u<7)%nat ->
 NpcDeepStaTlbRoute.route st q NpcDeepStaTlbPins.lanes=Some (port u) ->
 PipelineDataBypassSignals.sent st u.
Proof.
 intros I A. destruct (PipelineDrobAge.member _ _ _ _ A) as (l&M&F&D).
 unfold NpcDeepStaTlbRoute.fire in F. apply andb_true_iff in F as [V _].
 destruct M as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];
 do 7 (destruct u as [|u];[first [exact V|discriminate D]|]);lia.
Qed.
Lemma bits v:bitSlice v 12 32/1024=bitSlice v 22 32 /\ bitSlice v 12 32 mod 1024=bitSlice v 12 22.
Proof.
 split.
 - pose proof (WalkPhase.nested v 12 20 10 10 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as X.
   change (bitSlice (bitSlice v 12 32) 10 20=bitSlice v 22 32) in X. rewrite <-X.
   rewrite (bitSlice_alt _ 10 20) by lia. symmetry. apply Z.mod_small.
   pose proof (bitSlice_bounds 12 32 v) as A. change (0<=bitSlice v 12 32<1048576) in A.
   change (0<=bitSlice v 12 32/1024<1024). split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia.
 - pose proof (WalkPhase.nested v 12 20 0 10 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as X.
   change (bitSlice (bitSlice v 12 32) 0 10=bitSlice v 12 22) in X. rewrite <-X.
   rewrite (bitSlice_alt _ 0 10) by lia. unfold bitSlice'. rewrite Z.div_1_r. reflexivity.
Qed.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let z:=WalkNext.data old i.
Let v:=PipelineDataEffective.address env s j.
Hypothesis L:DutTrace.legal init env s (S j).
Lemma indices k u:(0<k<j)%nat -> (u<7)%nat ->
 PtwDrobHistory.origin s j i k (port u) ->
 PipelineDataMatch.va (fst(s k)) u=bitSlice v 12 32 ->
 z<>0 -> PipelineDataRoot.indices env s j.
Proof.
 intros K U O A NZ. pose proof (DutEdge.previous _ _ _ _ L) as J.
 pose proof (MatchPath.earlier _ _ _ _ k J ltac:(lia)) as W.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I.
 pose proof (PtwDrobHistory.delivered _ _ _ _ _ _ _ J I O) as Q. fold old z in Q.
 pose proof (proj1 (proj2 (proj2 (proj2 O)))) as X.
 pose proof (proj1 (PtwDrob.on_trace _ _ _ _ _ J I)) as Range.
 change (PtwDrobHistory.selected (fst(s k)) (PtwDrob.robno (fst(s j)) i)=Some (port u)) in X.
 rewrite (NpcDeepStaTlbRoute.selected_at _ _ _ _ _ W Range) in X.
 pose proof (sent _ _ _ U X) as V. rewrite Q in NZ.
 assert (Y:exists r a,PtwAligned.consistent z r a /\ a/1024=bitSlice v 22 32 /\
  (HumaWalkChecker.dut_descend (PtwObserved.pte z)=true -> a mod 1024=bitSlice v 12 22)).
 { rewrite Q,<-(proj1 (bits v)),<-(proj2 (bits v)),<-A.
   destruct (LoadLogic.flag (fst(s k)) (ReadZero.id(PtwDport.bypass (chan u)))) eqn:B.
   - exact (PipelineDataBypass.packet _ _ _ _ _ W (proj1 K) U B NZ V).
   - exact (PipelineDataCached.packet _ _ _ _ _ W (proj1 K) U B NZ). }
 destruct Y as (r&a&(_&Upper&_&Child)&Hi&Lo).
 unfold PipelineDataRoot.indices. fold old i z v.
 split.
 - rewrite Upper,Hi. pose proof (bitSlice_bounds 22 32 v) as H. change (0<=bitSlice v 22 32<1024) in H.
   symmetry. apply Z.mod_unique with (q:=r);lia.
 - intro T. unfold PtwRefFault.table in T. rewrite !andb_true_iff in T.
   assert (B:HumaWalkChecker.dut_descend (PtwObserved.pte z)=true) by exact (proj1 (proj1 T)).
   rewrite (Child B),(Lo B). pose proof (bitSlice_bounds 12 22 v) as H. change (0<=bitSlice v 12 22<1024) in H.
   symmetry. apply Z.mod_unique with (q:=PtwEdge.page_of (PtwObserved.pte z));lia.
Qed.
End Trace.
End PipelineDataIndices.
