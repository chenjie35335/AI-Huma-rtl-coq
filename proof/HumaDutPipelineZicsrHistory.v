From Huma Require Import HumaDutPipelineZicsrFetch.
From Huma Require Import HumaDutPipelineZicsrSide.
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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutFetchLine.

From Huma Require Import HumaDutSeqFetch HumaDutPclenShared HumaDutMatchSource
 HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutMatchFront HumaDutStq
 HumaDutNpcTrace HumaDutGprOrigin HumaDutGprOriginCert HumaDutGprCommit
 HumaDutGprSplit HumaDutGprTrace HumaDutNoWriteTrace HumaDutNoWrite HumaDutWb
 HumaDutGprAddr HumaDutGprData HumaDutRobFlags HumaDutRetire HumaDutCsrIrq
 HumaDutRobMask HumaDutReadTrace HumaDutStqProtocol HumaDutChecker HumaDutMatchReplay.

From Huma Require Import HumaDutSequential HumaDutGprPermit HumaDutGprOriginLink HumaDutGprOriginMatch.


From Huma Require Import HumaDutGrant HumaDutBankRead HumaDutCsrRead HumaDutLdEnable
 HumaDutModeNext HumaDutModeNextFlush HumaDutModeStep HumaDutTrapAgreement HumaDutTrapCases HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrSlots0 HumaDutCsr HumaDutModePolicy HumaDutCsrNormalMasks HumaDutCsrNormalFinal HumaDutCsrNormalInject HumaDutModeEvent HumaDutCsrAlias HumaDutBankRef HumaDutCsrReadonly HumaDutCsrSlots1 HumaDutCsrCommands HumaDutTransactions HumaDutCsrNormalMisaLink HumaDutCsrNormalPins HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4 HumaDutStoreRetirement HumaDutFenceNextEntry HumaDutFenceNextDenied HumaDutFence.
From Huma Require Import HumaDutFenceNextSlot HumaDutNormalBank HumaDutCsrPathExact HumaDutPipelineSeipPassive.
From Huma Require Import HumaDutPipelineFenceCsr HumaDutPipelineWidth HumaDutFenceNextControl
 HumaDutRobDoneGrant HumaDutRobDoneSpan HumaDutWbBase HumaDutSeip HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutPipelineFenceBank HumaDutPipelineWalk HumaDutFenceNextFetch
 HumaDutWalkNextMode HumaDutFrontRetired HumaDutFrontTranslation HumaDutRefinement
 HumaDutWalkTrace HumaDutFetchValid HumaDutPipelineStable.
From Huma Require Import HumaDutLdStep.
From Huma Require Import HumaDutPipelineFenceDecode.
From Huma Require Import HumaDutPipelineZicsrPorts HumaDutPipelineZicsrAddress
 HumaDutPipelineZicsrNext HumaDutPipelineZicsrRead HumaDutPipelineFenceTop
 HumaDutCsrPathField HumaDutCsrPathRequest HumaDutPipelineSeipKnownBus
 HumaDutPipelineSeipSurvivor HumaDutPipelineTrapEvent HumaDutPipelineTrapFault
 HumaDutPipelineIrqAdmits HumaDutIrqExact HumaDutModeNextCause HumaDutFenceNextDenied.
From Huma Require Import HumaDutPipelineZicsrRegisters.
From Huma Require Import HumaDutPipelineZicsrTop HumaDutPipelineZicsrBanks
 HumaDutPipelineZicsrStale HumaDutPipelineZicsrPermit HumaDutCsrPathBundle.
From Huma Require Import HumaDutPipelineZicsrGrant HumaDutCsrNormalImmediate HumaDutCsrNormalReadResult.
From Huma Require Import HumaDutPipelineZicsrPending.
From Huma Require Import HumaDutCsrPathPermit HumaDutCsrPathAccess.
From Huma Require Import HumaDutPipelineZicsrEnable.
From Huma Require Import HumaDutPipelineZicsrEpc HumaDutPipelineZicsrDelegate HumaDutPipelineZicsrVector HumaDutCsrNormalPins.
From Huma Require Import HumaDutPipelineStatusDelta HumaDutPipelineStatusWrite.
From Huma Require Import HumaDutPipelineZicsrReturn.
From Huma Require Import HumaDutPipelineZicsrReadOnly.
From Huma Require Import HumaDutPipelineZicsrWideTrap HumaDutPipelineZicsrWideBank HumaDutPipelineWideMasks.
From Huma Require Import HumaDutPipelineZicsrRetire HumaDutPipelineZicsrReadState HumaDutPipelineZicsrBankPrior
 HumaDutPipelineZicsrReadPending HumaDutPipelineZicsrReadTrap HumaDutPipelineStaleMasks HumaDutCsrNormalPort HumaDutCsrNormalBitMatch.
From Huma Require Import HumaDutPipelineZicsrBefore HumaDutPipelineZicsrBypass HumaDutPipelineZicsrSample.
From Huma Require Import HumaDutPipelineZicsrBuffered HumaDutCsrNormalPort.
From Huma Require Import HumaDutPipelineZicsrEndpoints HumaDutPipelineZicsrPlain HumaDutPipelineZicsrRaw
 HumaDutCsrNormalReadDut HumaDutCsrPathMachine HumaDutCsrNormalData HumaDutCsrWrite HumaDutCsrPathReadFamily
 HumaDutPipelineZicsrRegisters HumaDutPipelineZicsrBypass HumaDutPipelineZicsrPermit HumaDutCsrPathPermit
 HumaDutCsrPathAccess HumaDutSeip HumaDutCsrNormalPort HumaDutTrapNextIrq.
From Huma Require Import HumaCsrChecker HumaDutPipelineZicsrNarrow HumaDutIrqDeleg HumaDutCsrPathMachineMask
 HumaDutCsrPathMachineHeld HumaDutCsrPathTrapHeld HumaDutCsrPathCommit HumaDutCsrPathAliasRead
 HumaDutCsrNormalPort HumaDutCsrPathSource HumaDutCsrPathZicsr HumaDutPipelineStoreMasks.
From Huma Require Import HumaDutPipelineZicsrPlainWrite HumaDutCsrPathSStatus HumaDutCsrNormalPins HumaDutBankPins HumaStoreChecker HumaDutStatusBits
 HumaDutPipelineZicsrVector HumaDutPipelineZicsrDelegate HumaDutPipelineZicsrSide.
From Huma Require Import HumaDutPipelineZicsrSpecialWrite.
From Huma Require Import HumaDutPipelineZicsrLowWrite HumaDutPipelineStatusData.
From Huma Require Import HumaDutPipelineZicsrDelegated HumaDutCsrPathReads HumaDutCsrPathWrite.
From Huma Require Import HumaDutPipelineZicsrStatusBits HumaDutPipelineZicsrExtWrite HumaDutStatusShadow.
From Huma Require Import HumaDutPipelineZicsrStatusWrite HumaDutPipelineZicsrStatusZero HumaDutPipelineStatusData.
From Huma Require Import HumaDutPipelineZicsrBlind HumaDutCsrNormalTrim.
From Huma Require Import HumaDutPipelineZicsrTail.
From Huma Require Import HumaDutPipelineZicsrWrites HumaDutPrf HumaDutArb HumaDutPrfBank
 HumaDutArbReplay HumaDutStqDataProducer HumaDutStqDataForward HumaDutPipelineZicsrResult
 HumaDutPipelineZicsrValue HumaDutPipelineZicsrPins HumaDutCsrPathAliasWindow HumaDutCsrPathReadBanks HumaDutCsrPathHeld.
From Huma Require Import HumaDutPipelineZicsrReads HumaDutCsrPathPendingHold HumaDutCsrPathGroupDone
 HumaDutCsrPathCompletion HumaDutWbRobNonzero HumaDutGprLast HumaDutPipelineSeipOwner HumaDutCsrPathGprRoute.
From Huma Require Import HumaDutPipelineZicsrPulse HumaDutPipelineLastHit HumaDutPipelineLsu HumaDutGprLastPath
 HumaDutCsrPathClassHistory HumaDutWbRobTransition HumaDutWbRobExclusive HumaDutRobDonePhysical HumaDutArbResults
 HumaDutArbIssue HumaDutArbExec HumaDutRobDoneIndex.
From Huma Require Import HumaDutPipelineZicsrTiming.
From Huma Require Import HumaDutPipelineZicsrMasks HumaDutTrapNextWrite HumaDutStatusRoute.
From Huma Require Import HumaDutPipelineZicsrIdle HumaDutCsrNormalIssue HumaDutCsrNormalHistory
 HumaDutCsrNormalBuffer HumaDutCsrNormalSlotHistory HumaDutPipelineSeipSurvivor
 HumaDutPipelineSeipPrior HumaDutPipelineSeipInterrupted HumaDutPipelineSeipOff
 HumaDutPipelineZicsrStale HumaDutCsrPathLink HumaDutPipelineSeipAddress HumaDutCsrPathProgress HumaDutTrapPriority.
Module PipelineZicsrHistory.
Import Bus PipelineZicsrIdle.
Local Open Scope Z_scope.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let h:=CsrNormalHistory.last s j.
Let src:=CsrNormalSlotHistory.source s j.
Definition interrupted q:=
 (h<q /\ S q<j)%nat /\ PipelineSeipPrior.reason (fst(s q)) /\
 CsrNormalBuffer.issue (fst(s h))=true /\
 (forall t,(h<=t<j)%nat -> PipelineSeipSurvivor.free (fst(s t))) /\
 let y:=MatchReplay.dispatched s q 0%nat in
 CsrPathRequest.candidate y=true /\ CsrPathRequest.write y=true /\ CsrPathLink.fields src y.
Definition effect q:=
 let y:=MatchReplay.dispatched s q 0%nat in
 let a:=bitSlice y 20 32 in
 let v:=PipelineZicsrMasks.prior old a in
 let u:=if 4<=?LoadHistory.funct3 y then bitSlice y 15 20 else CsrNormalIssue.operand src in
 Z.land (Z.lxor v (CsrNormalBitMatch.drive (CsrNormalImmediate.command y) u v)) (affected (env j) old a).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis O:PipelineZicsrRetire.operation env s j.
Hypothesis Y:PipelineZicsrPermit.normal env s j.
Hypothesis W:CsrPathRequest.write x=false.
Lemma history:flag old 57254=true <-> exists q,interrupted q.
Proof.
 destruct O as (E&T&K&B). pose proof (B Y) as A.
 unfold old. rewrite <-(PipelineZicsrStale.fire _ _ _ _ L E N T K A).
 split.
 - intro G. pose proof (proj1 (PipelineZicsrStale.history _ _ _ _ L E N T K A W) G) as U.
   destruct U as (I&(q&J&(H&_&_&[[D _] F]&R)&_&Q)&Run&_).
   exists q. split;[unfold h;lia|]. exact (conj Q (conj I (conj Run (conj D (conj F R))))).
 - intros (q&[B0 B1]&_&I&Run&_). unfold PipelineSeipSurvivor.outstanding.
   split;[fold h;lia|exact (conj I Run)].
Qed.
Lemma changed q:interrupted q -> changes (env j) old=effect q.
Proof.
 intro I. pose proof (proj2 history (ex_intro _ q I)) as F.
 pose proof (proj2 (PipelineZicsrBuffered.selected old F (address old)) eq_refl) as G.
 destruct (CsrNormalIssue.trace _ _ _ _ _ L (StoreRetirement.active _ _ _ _ L (proj1 O)) G)
   as (_&_&D&_&_&U&V).
 destruct I as (_&_&_&_&_&_&C&M&B&A).
 fold src old in D,U,V. rewrite C in U. rewrite M,B in V.
 unfold changes. rewrite F. unfold delta. cbv zeta.
 rewrite U,V,<-D,A. reflexivity.
Qed.
Theorem eliminate:changes (env j) old=0 <-> forall q,interrupted q -> effect q=0.
Proof.
 split;[intros Z q I;now rewrite <-(changed _ I)|].
 intro B. destruct (flag old 57254) eqn:F.
 - destruct (proj1 history F) as [q I]. exact (eq_trans (changed _ I) (B _ I)).
 - unfold changes. rewrite F. reflexivity.
Qed.
Corollary quiet:
 (forall q,(h<q /\ S q<j)%nat -> CsrIrq.taken (fst(s q))=false /\ TrapPriority.pages (fst(s q))=0) ->
 changes (env j) old=0.
Proof.
 intros H. apply eliminate. intros q (B&[I|P]&_);destruct (H q B) as [R Z];[congruence|lia].
Qed.
Theorem pure_read:PipelineZicsrEndpoints.result env s j <->
 (Seip.stable (env j) old /\ (forall q,interrupted q -> effect q=0)) /\
 PipelineZicsrMasks.registers env s j.
Proof.
 rewrite (PipelineZicsrIdle.exact _ _ _ _ L N O Y). unfold PipelineZicsrIdle.result,idle,external.
 fold i x old. rewrite W,eliminate. reflexivity.
Qed.
Lemma injection:PipelineZicsrRetire.injection env s j <-> Seip.stable (env j) old /\ changes (env j) old=0.
Proof.
 rewrite (PipelineZicsrBefore.prior _ _ _ _ L).
 unfold PipelineZicsrBefore.injection. fold old i x. rewrite W.
 change ((if flag old 57254 then PipelineZicsrBefore.retained (env j) old else Seip.stable (env j) old) <->
      idle (env j) old).
 unfold old. rewrite <-(PipelineZicsrIdle.reads _ _ _ _ L N O Y).
 unfold PipelineZicsrReads.idle. fold old. destruct (flag old 57254) eqn:F;[exact (PipelineZicsrBuffered.exact _ F _)|reflexivity].
Qed.
Theorem bank:(forall n,(26<=n<=61)%nat -> PhysicalEvent.passes (fst(s(S j))) n) <->
 Seip.stable (env j) old /\ changes (env j) old=0.
Proof.
 pose proof O as (E&T&K&_). pose proof (proj2 (PipelineZicsrPermit.arbitration _ _ _ _ L E N T K) Y) as A.
 exact (iff_trans (PipelineZicsrRetire.bank _ _ _ _ L N O A) injection).
Qed.
Theorem checker_normal:PhysicalChecker.checked (fst(s(S j))) <->
 PipelineZicsrPermit.normal env s j /\ (Seip.stable (env j) old /\ changes (env j) old=0) /\
 PipelineZicsrReturn.returned env s j /\ PipelineZicsrFetch.matches old i.
Proof.
 rewrite (PipelineZicsrRetire.checker _ _ _ _ L N O). unfold PipelineZicsrRetire.agreement.
 rewrite injection. reflexivity.
Qed.
End Step.
Section Unconditional.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis O:PipelineZicsrRetire.operation env s j.
Hypothesis W:CsrPathRequest.write x=false.
Theorem checker:PhysicalChecker.checked (fst(s(S j))) <->
 PipelineZicsrPermit.normal env s j /\ (Seip.stable (env j) old /\ changes (env j) old=0) /\
 PipelineZicsrReturn.returned env s j /\ PipelineZicsrFetch.matches old i.
Proof.
 split.
 - intro C. pose proof (proj1 (proj1 (PipelineZicsrRetire.checker _ _ _ _ L N O) C)) as Y.
   exact (proj1 (checker_normal _ _ _ _ L N O Y W) C).
 - intro C. exact (proj2 (checker_normal _ _ _ _ L N O (proj1 C) W) C).
Qed.
Corollary necessary:PhysicalChecker.checked (fst(s(S j))) -> changes (env j) old=0.
Proof. intro C. exact (proj2 (proj1 (proj2 (proj1 checker C)))). Qed.
Corollary failed:changes (env j) old<>0 -> ~PhysicalChecker.checked (fst(s(S j))).
Proof. intros D C. exact (D (necessary C)). Qed.
End Unconditional.

End PipelineZicsrHistory.
