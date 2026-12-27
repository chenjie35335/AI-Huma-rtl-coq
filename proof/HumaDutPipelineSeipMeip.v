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
Module PipelineSeipMeip.
Local Open Scope Z_scope.
Import CsrPathMachineHeld PipelineSeipCapture.
Definition enabled st:=Z.testbit (word st 235490) 3=true /\ Z.testbit (word st 235486) 11=true.
Definition pulse pins:=flag pins 4=true /\ flag pins 3=true.
Lemma incoming st: enabled st -> Z.testbit (word st 235487) 11=true ->
 IrqWinner.incoming st=true.
Proof.
 intros [M E] P. unfold IrqWinner.incoming,IrqSources.mg,IrqAllow.gm,HumaCsr.any,
   HumaCsrChecker.global_m,HumaCsr.gate,HumaCsrChecker.source_m.
 cbn [HumaCsr.sw HumaCsr.ti HumaCsr.ex].
 rewrite (IrqSources.field st 11 ltac:(lia) eq_refl).
 unfold IrqSources.eligible,HumaCsrChecker.candidate_bit.
 rewrite !Z.mod_pow2_bits_low,M,E,P by lia. now rewrite !orb_true_r.
Qed.
Lemma interrupt init env s h: DutTrace.legal init env s (S h) ->
 MatchDecodeBus.powered (env h)=true -> MatchDecodeBus.powered (env(S h))=true ->
 flag (fst(s h)) 52768=true -> enabled (fst(s h)) -> pulse (env h) ->
 flag (fst(s(S h))) 236994=false -> CsrIrq.taken (fst(s(S h)))=true.
Proof.
 intros L P Q F [M E] [I X] D.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 pose proof (CsrPathSerialLive.executed _ _ H F) as U.
 destruct (Frame.at_edge _ _ _ _ L) as [f Z].
 rewrite (IrqWinner.taken _ _ Z (IrqDeleg.reachable _ _ _ _ L)),
   (PipelineSeipFront.ready _ _ Z D (PipelineSeipFront.full _ _ _ _ L P Q F)),andb_true_l.
 apply incoming.
 - split.
   + change (Z.testbit (word (fst(s(S h))) (physical MStatus)) 3=true).
     rewrite (CsrPathMachineHeld.step _ _ _ _ MStatus L P U). exact M.
   + change (Z.testbit (word (fst(s(S h))) (physical MIE)) 11=true).
     rewrite (CsrPathMachineHeld.step _ _ _ _ MIE L P U). exact E.
 - pose proof (CsrPathAliasWindow.step _ _ _ _ 11 L P U ltac:(lia)) as Y.
   change (Z.testbit (word (fst(s(S h))) 235487) 11=
      if flag (env h) 4 then flag (env h) 3 else CsrPathAliasWindow.pending_bit s h 11) in Y.
   now rewrite Y,I.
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
Theorem collision :
 (S h<j)%nat -> flag (fst(s h)) 52768=true -> enabled (fst(s h)) -> pulse (env h) ->
 flag (fst(s(S h))) 236994=false ->
 (forall t,(h<=t<j)%nat -> MatchDecodeBus.powered (env t)=true) ->
 CsrPathLink.unflushed s (S h) j ->
 bitSlice y 20 32=0x344 -> LoadHistory.funct3 y=5 ->
 Z.testbit (bitSlice y 15 20) 1<>Z.testbit (word old 235487) 1 ->
 ~PhysicalEvent.passes st 37 /\ ~PhysicalEvent.passes st 51.
Proof.
 intros J F M P R Run Quiet.
 assert (D:window env s h (S h) j).
 { split;[lia|]. split;[exact F|]. split.
   - exact (interrupt _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S h) L ltac:(lia))
       (Run h ltac:(lia)) (Run (S h) ltac:(lia)) F M P R).
   - split;[exact Run|]. intros t B C. apply Quiet;lia. }
 exact (PipelineSeipTrigger.fault _ _ _ _ L E N T K A W h (S h) D).
Qed.
End Trace.
End PipelineSeipMeip.
