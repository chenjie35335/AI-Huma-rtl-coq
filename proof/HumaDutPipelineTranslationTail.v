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
From Huma Require Import HumaDutPipelineDataIndices HumaDutPipelineStoreWalkVpn HumaDutPipelineSyncWidth
 HumaDutPipelineFaultRoot HumaDutPipelineAccess HumaDutPipelineWalkRequest.
From Huma Require Import HumaDutPipelinePermissionOrigin HumaDutPipelineStoreWalkLast HumaDutPipelineDataPermLoad.
From Huma Require Import HumaDutPipelineFaultIndices.
From Huma Require Import HumaDutPipelineSyncOpcode HumaDutPipelineDiagLoadRisk.
From Huma Require Import HumaDutPipelineDiagStaRisk HumaDutPipelineFaultDenied.
Module PipelineTranslationTail.
Import PipelineDataRoot PipelineDataGap PipelineTrapStepRecords.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let z:=WalkNext.data old i.
Let st:=StqProtocol.stores (LoadHistory.key x)=true.
Let ld:=LoadHistory.loads (LoadHistory.key x)=true.
Definition risk:=(st /\ PipelineStoreWalkVpn.risk env s j) \/ (ld /\ PipelineDrobLoadVpn.risk env s j).
Definition data:=LdEnable.trap old=false -> StqStaMode.direct old=false ->
 risk -> indices env s j.
Definition read_error:=(Bus.word old 89888=32 /\ PipelineDiagLoadRisk.risk env s j) \/
 (Bus.word old 89888=16 /\ PipelineDiagStaRisk.risk env s j).
Definition gap:=StqStaMode.direct old=false /\ page s j /\
 (PipelineSyncWidth.gap env s j \/ ~PipelineAccess.aligned env s j \/ read_error).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s (S j).
Lemma regular:~PipelineDataGap.gap env s j -> (PipelineDataRoot.data env s j <-> data).
Proof.
 intro G. unfold PipelineDataRoot.data,data. fold old x i st ld. split;intros R T D.
 - destruct (R T D) as [_ A].
   intros [[K _]|[K _]];apply A;auto.
 - pose proof (R T D) as A.
   assert (N0:StqFastTypeQNoA.rv32im s j) by (intros t m B;apply N;lia).
   assert (P:(st -> permit env s j true) /\ (ld -> permit env s j false)).
   { split;intro K.
     - destruct (PipelineStoreWalkLast.origin _ _ _ _ L E N0 T K) as (t&m&k&u&O&J&U&V&Z).
       exact (PipelinePermissionOrigin.access _ _ _ _ L E N0 t m k u true O J (proj2 U) (proj2 (Nat.leb_le _ _) (proj1 U)) D V Z).
     - destruct (PipelineDataPermLoad.origin _ _ _ _ L E N0 T K) as (t&m&k&u&O&J&U&V&Z).
       exact (PipelinePermissionOrigin.access _ _ _ _ L E N0 t m k u false O J ltac:(lia) (proj2 (Nat.leb_gt _ _) U) D V Z). }
   split;[exact P|]. intro M.
   assert (NZ:z<>0) by exact (PipelineDataRoot.nonzero env s j P M).
   assert (H:PtwRefResult.supported (bitSlice z 65 97) (bitSlice z 0 32)=true).
   { destruct (PtwRefResult.supported _ _) eqn:W;[reflexivity|]. exfalso. apply G. exact (conj T (conj D (conj M W))). }
   assert (Dec:indices env s j \/ ~indices env s j).
   { unfold indices. destruct (PtwRefFault.table _) eqn:Table;
     destruct (Z.eq_dec (bitSlice (WalkNext.data (fst(s j)) (Slots.slot (env(S j)))) 97 129 mod 4096) (bitSlice (PipelineDataEffective.address env s j) 22 32*4)),
       (Z.eq_dec (bitSlice (WalkNext.data (fst(s j)) (Slots.slot (env(S j)))) 32 64 mod 4096) (bitSlice (PipelineDataEffective.address env s j) 12 22*4));intuition discriminate. }
   destruct Dec as [Done|Miss];[exact Done|].
   destruct M as [K|K].
   + assert (B:PipelineSv32Store.permit old i=true).
     { unfold PipelineSv32Store.permit. rewrite D,PipelineDataGap.pair. fold z. rewrite H. exact (proj1 P K). }
     assert (C:~PipelineStoreWalkVpn.risk env s j) by (intro Z;apply Miss;apply A;left;auto).
     destruct (PipelineStoreWalkVpn.origin _ _ _ _ L E N T K D B C) as (k&n&U&I&V&O&Q).
     refine (PipelineDataIndices.indices _ _ _ _ L k (4+n)%nat U ltac:(lia) _ Q NZ).
     destruct n as [|[|[|n]]];[exact O|exact O|exact O|lia].
   + assert (B:PipelineSv32Load.permit old i=true).
     { unfold PipelineSv32Load.permit. rewrite D,PipelineDataGap.pair. fold z. rewrite H. exact (proj2 P K). }
     assert (C:~PipelineDrobLoadVpn.risk env s j) by (intro Z;apply Miss;apply A;right;auto).
     destruct (PipelineDrobLoadVpn.origin _ _ _ _ L E N T K D B C) as (k&n&U&I&O&Q).
     refine (PipelineDataIndices.indices _ _ _ _ L k n U ltac:(lia) _ Q NZ).
     destruct n as [|[|[|[|n]]]];[exact O|exact O|exact O|exact O|lia].
Qed.
Lemma synchronous:CsrIrq.synchronous old=true -> (PipelineFaultRoot.fault env s j <-> ~gap).
Proof.
 intro Y. unfold PipelineFaultRoot.fault,gap. fold old.
 assert (A:page s j -> (PipelineSyncFetch.access env s j <-> PipelineSyncWidth.needs env s j)).
 { exact (PipelineSyncWidth.exact _ _ _ _ L E ltac:(intros a b T;apply N;lia) Y). }
 unfold PipelineSyncWidth.needs in A. fold old i in A.
 assert (Load:Bus.word old 89888=32 -> ~PipelineSyncWidth.gap env s j ->
    (PipelineTrapDiag.written env s j=Some (PipelineDataEffective.address env s j) <-> ~PipelineDiagLoadRisk.risk env s j)).
 { intros Ld Good. pose proof (PipelineSyncWidth.widths x true (PipelineSyncOpcode.encoded _ _ _ _ true L
        ltac:(intros a b T;apply N;lia) E Y Ld)) as Wd.
   exact (PipelineDiagLoadRisk.exact _ _ _ _ L E N Y Ld (proj2 Wd Good)). }
 assert (Store:Bus.word old 89888=16 ->
    (PipelineTrapDiag.written env s j=Some (PipelineDataEffective.address env s j) <-> ~PipelineDiagStaRisk.risk env s j)).
 { exact (PipelineDiagStaRisk.exact _ _ _ _ L E N Y). }
 split.
 - intros R (D&P&G). destruct (R D P) as [B [W _]]. apply (proj1 (A P)) in B.
   destruct G as [H|[H|[[Ld Risk]|[St Risk]]]];[tauto|tauto|exact (proj1 (Load Ld (proj1 B)) W Risk)|exact (proj1 (Store St) W Risk)].
 - intros G D P.
   assert (Good:~PipelineSyncWidth.gap env s j) by (intro H;apply G;auto).
   assert (Clear:~read_error) by (intro H;apply G;auto).
   assert (W:PipelineTrapDiag.written env s j=Some (PipelineDataEffective.address env s j)).
   { destruct P as [St|Ld].
     - apply (proj2 (Store St)). intro X. apply Clear. right;auto.
     - apply (proj2 (Load Ld Good)). intro X. apply Clear. left;auto. }
   split.
   2:exact (conj W (PipelineFaultIndices.both _ _ _ _ L E N Y D P W)).
   apply (proj2 (A P)). split;[exact Good|]. split.
   2:exact (PipelineFaultDenied.both _ _ _ _ L E N Y D P).
   unfold PipelineAccess.aligned. cbv zeta. split;intro Q. all:
    match goal with |- ?u=0=>destruct (Z.eq_dec u 0) end;[assumption|exfalso;apply G;split;[exact D|];split;[exact P|];right;left;unfold PipelineAccess.aligned;cbv zeta;tauto].
Qed.
End Trace.
End PipelineTranslationTail.
