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
Module PipelineSeipSignal.
Local Open Scope Z_scope.
Import CsrPathAliasPending CsrPathWrite CsrPathInject PipelineSeipMeip PipelineSeipCapture.
Lemma retain init env s q:DutTrace.legal init env s (S q) ->
 MatchDecodeBus.powered (env q)=true ->
 (flag (fst(s q)) 89879=false \/ CsrIrq.taken (fst(s q))=true) ->
 CsrPathAliasWindow.pending_bit s (S q) 1=CsrPathAliasWindow.pending_bit s q 1.
Proof.
 intros L P [N|N];[exact (CsrPathAliasWindow.step _ _ _ _ 1 L P N ltac:(lia))|].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 assert (No:flag (fst(s q)) 57254=false).
 { apply (Grant.trapped _ _ H). unfold LdEnable.trap. rewrite N. reflexivity. }
 unfold CsrPathAliasWindow.pending_bit. rewrite (CsrPathStep.step _ _ _ _ L). unfold CsrPathStep.advance.
 unfold MatchDecodeBus.powered in P. rewrite P. unfold drive,on_edge,pending,machine,supervisor,CsrReadonly.write.
 rewrite No. cbn [andb orb].
 destruct (flag (env q) 4 || flag (env q) 6 || flag (env q) 8);[rewrite injected by lia|];reflexivity.
Qed.
Lemma span init env s h j:DutTrace.legal init env s j -> (h<=j)%nat ->
 (forall t,(h<=t<j)%nat -> MatchDecodeBus.powered (env t)=true /\
 (flag (fst(s t)) 89879=false \/ CsrIrq.taken (fst(s t))=true)) ->
 CsrPathAliasWindow.pending_bit s j 1=CsrPathAliasWindow.pending_bit s h 1.
Proof.
 intros L J Run. induction j as [|j IH];[replace h with O by lia;reflexivity|].
 destruct (Nat.eq_dec h (S j)) as [->|Ne];[reflexivity|].
 destruct (Run j ltac:(lia)) as [P Q]. rewrite (retain _ _ _ _ L P Q).
 apply (IH (DutEdge.previous _ _ _ _ L) ltac:(lia)). intros t T. apply Run;lia.
Qed.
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
Variable h:nat.
Let y:=MatchReplay.dispatched s (S h) O.
Theorem ssip :
 (S h<j)%nat -> flag (fst(s h)) 52768=true -> enabled (fst(s h)) -> pulse (env h) ->
 flag (fst(s(S h))) 236994=false ->
 (forall t,(h<=t<j)%nat -> MatchDecodeBus.powered (env t)=true) ->
 CsrPathLink.unflushed s (S h) j ->
 bitSlice y 20 32=0x344 -> LoadHistory.funct3 y=5 ->
 Z.testbit (bitSlice y 15 20) 1<>Z.testbit (word (fst(s h)) 235487) 1 ->
 ~PhysicalEvent.passes st 37 /\ ~PhysicalEvent.passes st 51.
Proof.
 intros J F M P R Run Quiet Addr Fun Bit.
 refine (collision _ _ _ _ L E N T K A W h J F M P R Run Quiet Addr Fun _).
 change (Z.testbit (bitSlice y 15 20) 1<>CsrPathAliasWindow.pending_bit s j 1).
 pose proof (DutEdge.previous _ _ _ _ L) as E0.
 assert (D:forall t,(h<=t<j)%nat -> MatchDecodeBus.powered (env t)=true /\
    (flag (fst(s t)) 89879=false \/ CsrIrq.taken (fst(s t))=true)).
 { intros t Z. split;[exact (Run t Z)|].
   destruct (Nat.eq_dec t h) as [->|Ne].
   - destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ h E0 ltac:(lia))) as [d H].
     left. exact (CsrPathSerialLive.executed _ _ H F).
   - destruct (Nat.eq_dec t (S h)) as [->|Ne2].
     + right. exact (interrupt _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S h) L ltac:(lia))
         (Run h ltac:(lia)) (Run (S h) ltac:(lia)) F M P R).
     + left. apply Quiet;lia. }
 rewrite (span _ _ _ h _ E0 ltac:(lia) D). exact Bit.
Qed.
End Trace.
End PipelineSeipSignal.
