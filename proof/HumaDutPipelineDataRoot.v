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
Module PipelineDataRoot.
Import PipelineDataGap.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let z:=WalkNext.data old i.
Let addr:=bitSlice z 97 129.
Let v:=PipelineDataEffective.address env s j.
Let table:=PtwRefFault.table (PipelineDataExact.root old i).
Let st:=StqProtocol.stores (LoadHistory.key x)=true.
Let ld:=LoadHistory.loads (LoadHistory.key x)=true.
Definition root:=addr/4096=bitSlice (word old 235481) 0 20.
Definition indices:=addr mod 4096=bitSlice v 22 32*4 /\
 (table=true -> bitSlice z 32 64 mod 4096=bitSlice v 12 22*4).
Definition gap:=LdEnable.trap old=false /\ StqStaMode.direct old=false /\
 (st \/ ld) /\ z<>0 /\ ~root.
Definition data:=LdEnable.trap old=false -> StqStaMode.direct old=false ->
 ((st -> permit env s j true) /\ (ld -> permit env s j false)) /\ (st \/ ld -> indices).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Lemma address: z<>0 -> (PipelineDataPacket.addresses env s j <-> root /\ indices).
Proof.
 intro NZ. destruct (PipelineDataPacket.packet _ _ _ _ L E NZ) as (r&a&_&U&_&Child).
 unfold PipelineDataPacket.addresses,root,indices,PipelineDataExact.upper,PipelineDataExact.lower.
 fold old i v z addr table.
 pose proof (bitSlice_bounds 22 32 v) as B. change (0<=bitSlice v 22 32<1024) in B.
 assert (Y:table=true -> bitSlice z 32 64/4096=bitSlice (PipelineDataExact.root old i) 10 30).
 { intro T. unfold table,PtwRefFault.table in T. rewrite !andb_true_iff in T.
   specialize (Child (proj1 (proj1 T))). fold old i z in Child. rewrite Child.
   rewrite (bitSlice_alt _ 10 30) by lia.
   symmetry. apply Z.div_unique with (r:=a mod 1024*4).
   - pose proof (Z.mod_pos_bound a 1024 ltac:(lia)). lia.
   - change ((PtwEdge.page_of (PtwObserved.pte z)*1024+a mod 1024)*4=
       4096*PtwEdge.page_of (PtwObserved.pte z)+a mod 1024*4). lia. }
 pose proof (Z.div_mod addr 4096 ltac:(lia)) as Q1. pose proof (Z.mod_pos_bound addr 4096 ltac:(lia)) as Q2.
 pose proof (Z.div_mod (bitSlice z 32 64) 4096 ltac:(lia)) as Q3.
 split.
 - intros [A C]. split;[lia|]. split;[lia|]. intro T. specialize (C T). specialize (Y T). lia.
 - intros (R&A&C). split;[lia|]. intro T. specialize (C T). specialize (Y T). lia.
Qed.
Lemma nonzero: (st -> permit env s j true) /\ (ld -> permit env s j false) -> st \/ ld -> z<>0.
Proof.
 intros [A B] [T|T] Q;[pose proof (A T) as P|pose proof (B T) as P];
 unfold permit in P;fold old i z in P;rewrite Q in P;discriminate.
Qed.
Theorem regular:PipelineDataGap.data env s j <-> ~gap /\ data.
Proof.
 unfold PipelineDataGap.data,gap,data. fold old i x st ld. split.
 - intro A. split.
   + intros (T&D&M&NZ&G). exact (G (proj1 (proj1 (address NZ) (proj2 (A T D) M)))).
   + intros T D. destruct (A T D) as [P R]. split;[exact P|]. intro M.
     exact (proj2 (proj1 (address (nonzero P M)) (R M))).
 - intros [G A] T D. destruct (A T D) as [P R]. split;[exact P|]. intro M.
   pose proof (nonzero P M) as NZ. apply (proj2 (address NZ)). split;[|exact (R M)].
   unfold root. destruct (Z.eq_dec (addr/4096) (bitSlice (word old 235481) 0 20));[assumption|].
   exfalso. apply G. repeat split;assumption.
Qed.
End Trace.
End PipelineDataRoot.
