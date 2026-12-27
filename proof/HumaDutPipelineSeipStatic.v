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
From Huma Require Import HumaDutParcels HumaDutWalkPorts HumaDutRefinement
 HumaDutPtwNextRefRecords HumaDutPtwNextIwalk HumaDutPtwNextLookupRecords HumaDutPtwNextItlb
 HumaDutPtwNextRetire HumaDutWalkNextIqRoute HumaDutWalkNextIqOrigin HumaDutWalkNextMode
 HumaDutWalkNextBareReply HumaDutPtwNextRecords.
From Huma Require Import HumaDutNormalBank HumaDutTrapNextSeip HumaDutCsrNormalAlias
 HumaDutSeip HumaDutCsrPrecise HumaDutCsrWrite HumaDutIrqCapture HumaDutIrqBits.
From Huma Require Import HumaDutCsrPathTerminal HumaDutCsrPathOrdinary HumaDutCsrPathCommand HumaDutRobDoneSpan
 HumaDutTrapNextEpc HumaDutTrapNextVector HumaDutTrapNextIrq HumaDutTrapNextAdmits.
From Huma Require Import HumaDutPipelineSeipOrigin HumaDutCsrPathExact HumaDutCsrPathCommit HumaDutKnownMismatch HumaDutCsrNormalHistory.

From Huma Require Import HumaDutPipelineSeipPassive HumaDutPipelineSeipContinuous
 HumaDutPipelineSeipFailure HumaDutCsrPathRequest HumaDutCsrPathRoute HumaDutCsrPathHead
 HumaDutCsrPathClassHistory HumaDutCsrPathField HumaDutStqFastTypeQNoA HumaDutFrontRetired
 HumaDutPipelineWidth.
From Huma Require Import HumaDutPipelineSeipRoute HumaDutCsrPathProgress
 HumaDutCsrPathAllocation HumaDutCsrPathSerialLive HumaDutCsrPathLink HumaDutCsrPathWindow 
 HumaDutCsrNormalImmediate HumaDutCsrNormalIssue HumaDutCsrNormalSlotHistory HumaDutCsrNormalBuffer.
From Huma Require Import HumaDutPipelineSeipPacket HumaDutPipelineSeipOff HumaDutPipelineSeipAddress
 HumaDutMatchDecodeBus HumaDutRobDoneCapacity HumaDutWbRobRetained HumaDutWbRobNonzero HumaDutNpcRob
 HumaDutGprIqDispatch HumaDutCsrPathRowIssue HumaDutCsrPathField HumaDutCsrPathClassHistory.
From Huma Require Import HumaDutCsrPathWrite HumaDutCsrPathBits HumaDutCsrPathReads HumaDutCsrNormalPort HumaDutCsrNormalReadDut HumaDutStatusBits HumaDutCsrPathZicsr HumaDutCsrNormalImmediate HumaDutCsrNormalAlias.
From Huma Require Import HumaDutPipelineSeipReplay HumaDutPipelineSeipMasked HumaDutPipelineSeipPrior.
From Huma Require Import HumaDutCsrNormalBitMatch HumaDutCsrNormalAligned HumaDutCsrNormalData
 HumaDutCsrPathMachine HumaDutCsrPathSupervisor HumaDutCsrPathPermit HumaDutModeTrace.
From Huma Require Import HumaDutPipelineSeipReference.
From Huma Require Import HumaDutPipelineSeipFull HumaDutCsrPathPacket HumaDutCsrPathView HumaDutCsrNormalReadResult HumaCsrChecker.
From Huma Require Import HumaDutPipelineSeipRv32 HumaDutPipelineSeipInterrupted HumaDutPipelineSeipReason.
From Huma Require Import HumaDutPipelineSeipGrant HumaDutPipelineSeipZicsr HumaDutCsrPathBundle.

From Huma Require Import HumaDutPipelineSeipIssued.
From Huma Require Import HumaDutPipelineSeipProgress HumaDutPipelineSeipImmediate HumaDutPipelineSeipOwner.
From Huma Require Import HumaDutPipelineSeipActive HumaDutPipelineSeipDecode HumaDutPipelineSeipKnownBus
 HumaDutStqFastTypeLink HumaDutStqFastTypeRetire HumaDutGprPositive HumaDutSqNextReplay
 HumaDutRobDonePhysical HumaDutGprOrigin HumaDutCsrPathProgress.
From Huma Require Import HumaDutCsrNormalRequest HumaDutPipelineSeipRegister HumaDutTrapPriority.
From Huma Require Import HumaDutPipelineSeipSurvivor HumaDutPipelineSeipLeak HumaDutPipelineSeipHandshake
 HumaDutReadZero.
From Huma Require Import HumaDutPipelineSeipCapture.
From Huma Require Import HumaDutPipelineSeipResidual.
From Huma Require Import HumaDutPipelineSeipTrigger HumaDutPipelineSeipFront HumaDutCsrPathMachineHeld
 HumaDutCsrPathAliasWindow HumaDutIrqDeleg HumaDutIrqSources HumaDutIrqWinner HumaDutIrqAllow
 HumaDutIrqEnabled HumaCsr.
From Huma Require Import HumaDutPipelineSeipMeip HumaDutCsrPathStep HumaDutCsrPathInject
 HumaDutCsrPathAliasPending HumaDutCsrPathWrite.
From Huma Require Import HumaDutPipelineSeipSignal HumaDutPipelineSeipBranch.
From Huma Require Import HumaDutPipelineSeipStaged HumaDutBankStep HumaDutBankPins HumaDutBankDut
 HumaDutCsrNormalBank HumaDutCsrNormalStep HumaDutCsrNormalDut HumaDutMatchFtqLogic.
Module PipelineSeipStatic.
Local Open Scope Z_scope.
Import BankPins CsrRoute PhysicalEvent PhysicalCsr.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let i:=Slots.slot (env (S j)).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let x:=Sequential.fetch env s j i.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis T:LdEnable.trap old=false.
Hypothesis K:CsrPathRequest.candidate x=true.
Hypothesis A:In (bitSlice x 20 32) PipelineSeipKnownBus.addresses.
Hypothesis W:CsrPathRequest.write x=false.
Lemma off a: BankRef.enabled st a=false.
Proof.
 rewrite CsrPathRoute.select. unfold st.
 rewrite (PipelineSeipReference.request _ _ _ _ L E).
 fold i old. fold x. now rewrite W,!andb_false_r,andb_false_l.
Qed.
Definition neutral c:=CsrReadonly.write old (addr c)=true ->
 CsrNormalPort.result old=word st (pre (cs c)).
Lemma aligned n c: (27<=n<=61)%nat -> registered n=Some (cs c) ->
 word st (spec (cs c))=word st (pre (cs c)) ->
 word st (post (cs c))=(if CsrReadonly.write old (addr c) then word old 323818 else word st (pre (cs c))) ->
 (passes st n <-> neutral c).
Proof.
 intros I R S0 D.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (validated _ _ R) as V.
 destruct (Slots.on_trace _ _ _ _ L) as [B U].
 pose proof (StoreRetirement.active _ _ _ _ L E) as G.
 rewrite (CsrPrecise.exact_value d st H n (cs c) i G I V B (U _ (proj1 V))).
 pose proof (PipelineSeipLeak.last _ _ _ _ L E N T K A) as Count.
 pose proof (proj2 (CsrPathExact.terminal_iff _ _ _ _ L E) Count) as Term.
 fold i st in Term. unfold neutral,sampled. rewrite Term,D,S0.
 pose proof (CsrNormalPort.edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as P.
 fold old in P. rewrite P. destruct (CsrReadonly.write old (addr c));intuition congruence.
Qed.
Lemma bank n c:(27<=n<=61)%nat -> registered n=Some (cs c) ->
 BankPins.lookup n=Some c -> CsrNormalBank.shared n=true ->
 (passes st n <-> neutral c).
Proof.
 intros I R Q U. apply (aligned _ _ I R).
 - destruct (Frame.at_edge _ _ _ _ L) as [d H].
   pose proof (MatchFtqBus.same _ _ _ _ _ (BankPins.references n c Q d st H (StoreRetirement.active _ _ _ _ L E))) as Z.
   unfold spec_value in Z. rewrite off in Z. exact Z.
 - destruct (DutEdge.at_edge _ _ _ _ L) as [d [H Y]].
   pose proof (BankDut.captured _ _ Q d old st H Y) as Z.
   unfold dut_value in Z. rewrite (proj1 (proj2 (proj2 (CsrNormalBank.shape n c U Q)))) in Z. exact Z.
Qed.
Lemma normal n c:(27<=n<=61)%nat -> registered n=Some (cs c) ->
 CsrNormalPins.lookup n=Some c -> CsrIrq.arbitration old st ->
 (passes st n <-> neutral c).
Proof.
 intros I R Q U. apply (aligned _ _ I R).
 - destruct (Frame.at_edge _ _ _ _ L) as [d H].
   pose proof (StoreRetirement.active _ _ _ _ L E) as G.
   destruct (CsrNormal.selectors _ _ _ H G U T) as [M B].
   pose proof (MatchFtqBus.same _ _ _ _ _ (CsrNormalPins.references n c Q d st H G M B)) as Z.
   unfold CsrNormalPins.value_of in Z. rewrite off in Z. exact Z.
 - destruct (DutEdge.at_edge _ _ _ _ L) as [d [H Y]].
   exact (CsrNormalDut.captured _ _ Q d old st H Y T).
Qed.
End Trace.
End PipelineSeipStatic.
