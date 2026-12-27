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
Module PipelineSeipTrigger.
Import PipelineSeipCapture.
Lemma selected init env s j h q:
 DutTrace.legal init env s j -> window env s h q j -> DutTrace.signal (env j) reset_n_id 1 1 ->
 CsrNormalBuffer.issue (fst(s h))=CsrPathRequest.write (MatchReplay.dispatched s q O).
Proof.
 intros L D Run.
 pose proof (retained _ _ _ _ _ _ L D) as (T&B&F).
 destruct D as (J&_&I&_&Flush).
 pose proof (WbRobRetained.prefix _ _ _ _ (S q) L ltac:(lia)) as P.
 pose proof (DutEdge.previous _ _ _ _ P) as U.
 assert (E:Priority.event (env q) (env (S q)) (fst(s q)) O).
 { split.
   - destruct (Nat.eq_dec (S q) j) as [->|N].
     + exact Run.
     + exact (PipelineSeipInterrupted.running _ _ _ _ P (F (S q) ltac:(lia))).
   - split;[exact (PipelineSeipInterrupted.running _ _ _ _ U (F q ltac:(lia)))|].
     destruct (Frame.at_edge _ _ _ _ U) as [d H].
     assert (W:flag (fst(s q)) 89879=true).
     { apply (ModeEvent.flush _ _ H). unfold LdEnable.trap. rewrite I. reflexivity. }
     unfold flag in W. apply Z.eqb_eq in W.
     unfold EdgeRetire.rob_valid. rewrite (NpcRob.flush_mask _ _ H ltac:(lia)). reflexivity. }
 assert (V:CsrPathWindow.live s h q).
 { split;[lia|]. split;[exact B|]. intros k Y. apply F;lia. }
 assert (R:CsrPathLink.unflushed s h q) by (intros k Y;apply Flush;lia).
 set (x:=MatchReplay.dispatched s q O).
 destruct (CsrPathSerialLive.trace _ _ _ _ _ _ P E V R) as (K&u&p&G&row&[Z [_ Take]]&Put).
 pose proof (proj1 (CsrPathClassHistory.decoded _ _ _ _ _ P E K)) as X.
 assert (Fields:CsrPathLink.fields (CsrPathLink.src s h) x).
 { refine (proj2 (PipelineSeipPacket.single _ _ _ _ _ _ P E K (conj V (or_intror R)) X _)).
   intros t m A. destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ U A G) as [<- <-].
   apply (GprIqDispatch.select _ _ _ _ _ _ _ U A
     (proj2 (CsrPathClassHistory.decoded _ _ _ _ _ P E K) _ _ A)).
   exists row,0%nat. split;[exact Z|]. split;[lia|]. split;[reflexivity|exact (conj Put Take)]. }
 exact (CsrPathLink.issue _ _ _ _ _ _ U V Fields).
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
Variable h q:nat.
Hypothesis D:window env s h q j.
Let y:=MatchReplay.dispatched s q O.
Theorem fault: bitSlice y 20 32=0x344 -> LoadHistory.funct3 y=5 ->
 Z.testbit (bitSlice y 15 20) 1<>Z.testbit (word old 235487) 1 ->
 ~PhysicalEvent.passes st 37 /\ ~PhysicalEvent.passes st 51.
Proof.
 intros Addr F U.
 assert (B:CsrNormalBuffer.issue (fst(s h))=true).
 { rewrite (selected _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) D (proj1 (proj2 E))).
   fold y. unfold CsrPathRequest.write. rewrite F. reflexivity. }
 exact (PipelineSeipResidual.ssip _ _ _ _ L E N T K A W h q D B Addr F U).
Qed.
End Trace.
End PipelineSeipTrigger.
