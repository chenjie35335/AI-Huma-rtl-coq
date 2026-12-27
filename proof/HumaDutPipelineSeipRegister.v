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
Module PipelineSeipRegister.
Import PipelineSeipReference PipelineSeipRv32 PipelineSeipImmediate PipelineSeipZicsr.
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
Theorem decoded:RobFlags.kind old i=7.
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (RobPhysical.event _ _ _ _ _ L E) as [I _].
 pose proof (GprPositive.no_fault _ _ _ _ _ P I (StqFastTypeRetire.clean _ _ _ _ _ L I E T)) as D.
 pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as U. fold i in U,I. fold x in U.
 assert (Y:StqFastTypeLink.kind (GprOrigin.source s j i)=7).
 { apply (PipelineSeipDecode.row _ _ _ _ (RobPhysical.index old i) P).
   - change (CsrPathRequest.candidate (GprOriginMatch.insn (GprOrigin.source s j i))=true).
     rewrite U. exact K.
   - change (In (bitSlice (GprOriginMatch.insn (GprOrigin.source s j i)) 20 32) PipelineSeipKnownBus.addresses).
     rewrite U. exact A.
   - exact D. }
 pose proof (proj1 (proj2 (SqNextReplay.event _ _ _ _ _ L E))) as G.
 assert (J:=CsrPathCommit.positive _ _ _ _ L E).
 unfold i,old in *. destruct j as [|k];[contradiction|].
 rewrite <- (StqFastTypeLink.selected _ _ _ _ _ P I),<- G in Y. exact Y.
Qed.
Theorem fired:CsrPathProgress.fired env s j.
Proof. exact (PipelineSeipOwner.fired _ _ _ _ _ L E N decoded T). Qed.
Theorem fresh:CsrPathRequest.write x=true ->
 CsrPathRoute.grant old i=true /\ ~PipelineSeipAddress.stale s j.
Proof. exact (PipelineSeipProgress.fresh _ _ _ _ L E N decoded T). Qed.
Theorem consistent:CsrPathRequest.write x=true -> CsrPathBundle.operands env s j old x ->
 CsrPathBundle.consistent env s j old st i.
Proof.
 intros W B. unfold CsrPathBundle.consistent. rewrite T. cbv zeta. unfold old,i.
 rewrite (PipelineSeipProgress.source _ _ _ _ L E N).
 exact (conj (PipelineSeipProgress.progress _ _ _ _ L E N decoded W) B).
Qed.
Hypothesis C:CsrIrq.arbitration old st.
Theorem masks : CsrPathRequest.write x=true -> compatible env s j i ->
 agrees s j st x 1 -> agrees s j st x 5 ->
 (flag (env j) 6=false -> agrees s j st x 9) ->
 let P:=(flag (env j) 6=true -> flag (env j) 5=sets old st x 9) in
 (PhysicalEvent.passes st 37 <-> P) /\ (PhysicalEvent.passes st 51 <-> P).
Proof. exact (PipelineSeipActive.masks _ _ _ _ L E N decoded T C). Qed.
Theorem immediate : CsrPathRequest.write x=true -> (4<=?LoadHistory.funct3 x)=true -> compatible env s j i ->
 (PhysicalEvent.passes st 37 <-> permits env s j) /\ (PhysicalEvent.passes st 51 <-> permits env s j).
Proof. exact (PipelineSeipActive.immediate _ _ _ _ L E N decoded T C). Qed.
Theorem csrrwi : LoadHistory.funct3 x=5 ->
 (PhysicalEvent.passes st 37 <-> permits env s j) /\ (PhysicalEvent.passes st 51 <-> permits env s j).
Proof. exact (PipelineSeipActive.csrrwi _ _ _ _ L E N decoded T C). Qed.
End Trace.
End PipelineSeipRegister.
