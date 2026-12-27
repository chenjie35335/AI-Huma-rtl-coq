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
Module PipelineSeipStaged.
Local Open Scope Z_scope.
Import PipelineSeipCapture PipelineSeipMeip PipelineSeipSurvivor CsrNormalBuffer CsrNormalHistory.
Definition pulse_at (env:nat->State) (s:nat->IFF) h j :=
 let t:=fst(s h) in
 (S h<j)%nat /\ flag t 52768=true /\ enabled t /\ pulse (env h) /\ PipelineSeipBranch.idle t /\
 (forall u,(h<=u<j)%nat -> MatchDecodeBus.powered (env u)=true) /\
 CsrPathLink.unflushed s (S h) j.
Lemma capture init env s j h: DutTrace.legal init env s j -> pulse_at env s h j ->
 window env s h (S h) j.
Proof.
 intros L (J&F&M&P&B&R&U). split;[lia|]. split;[exact F|]. split.
 - pose proof (WbRobRetained.prefix _ _ _ _ (S h) L ltac:(lia)) as X.
   exact (interrupt _ _ _ _ X (R h ltac:(lia)) (R (S h) ltac:(lia)) F M P (PipelineSeipBranch.clear _ _ _ _ X B)).
 - split;[exact R|]. intros t Y G. apply U;lia.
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
Let ex:=fst(s h).
Hypothesis D:pulse_at env s h j.
Hypothesis F:func ex=5.
Lemma issued:issue ex=true.
Proof.
 pose proof (proj1 D) as J.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ h L ltac:(lia))) as [d H].
 unfold ex in F |- *. rewrite (CsrNormalRequest.enable _ _ H),(proj1 (proj2 D)),F. reflexivity.
Qed.
Lemma latest:outstanding s j /\ last s j=h.
Proof.
 pose proof (proj1 D) as J.
 pose proof (capture _ _ _ _ _ (DutEdge.previous _ _ _ _ L) D) as Y.
 destruct (interrupted _ _ _ _ L E N T K A W _ _ Y issued) as [R [[U _] _]].
 pose proof (CsrPathProgress.precedence s h j ltac:(lia) issued) as B. exact (conj R (Nat.le_antisymm (last s j) h ltac:(lia) B)).
Qed.
Theorem command :
 flag old 57254=true /\ word old 235494=word ex 236238 /\
 CsrNormalPort.result old=src ex.
Proof.
 destruct latest as [R HH]. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (CsrPathCommit.positive _ _ _ _ L E) as J.
 pose proof (proj2 (PipelineSeipSurvivor.grant _ _ _ _ L E N T K A) R) as G.
 destruct (CsrNormalHistory.past _ _ _ _ P J (proj2 (live _ _ _ _ P J) R)) as (_&_&Q&U&B).
 unfold packet in Q,U,B. rewrite HH in Q,U,B. fold old ex in Q,U,B.
 pose proof (proj1 D) as X.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ h P ltac:(lia))) as [d H].
 split.
 - pose proof (CsrPathRoute.dut _ _ _ _ L E (word old 235494)) as Z.
   fold old st i in Z,G. rewrite G,Z.eqb_refl in Z.
   exact (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ Z)))).
 - split;[exact (eq_trans B (CsrNormalRequest.index _ _ H issued))|].
   unfold CsrNormalPort.result. unfold op in Q. rewrite Q,U,F. reflexivity.
Qed.
Lemma ssip:word ex 236238=0x344 -> Z.testbit (src ex) 1<>Z.testbit (word ex 235487) 1 ->
 ~PhysicalEvent.passes st 37 /\ ~PhysicalEvent.passes st 51.
Proof.
 intros Addr Bit. destruct latest as [R HH].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (capture _ _ _ _ _ P D) as (J&V&I&Pow&Flush).
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ h P ltac:(lia))) as [d H].
 assert (Stable:CsrPathAliasWindow.pending_bit s j 1=CsrPathAliasWindow.pending_bit s h 1).
 { apply (PipelineSeipSignal.span _ _ _ h j P ltac:(lia)). intros t Y. split;[apply Pow;lia|].
   destruct (Nat.eq_dec t h) as [->|Ne];[left;exact (CsrPathSerialLive.executed _ _ H V)|].
   destruct (Nat.eq_dec t (S h)) as [->|Ne2];[right;exact I|left;apply Flush;lia]. }
 assert (Z:PipelineSeipLeak.leak env s j).
 { split;[exact R|]. left. unfold PipelineSeipLeak.changes. cbv zeta. unfold packet. rewrite HH. fold ex.
   split;[left;exact (eq_trans (CsrNormalRequest.index _ _ H issued) Addr)|].
   unfold PipelineSeipReplay.apply,op. unfold CsrPathAliasWindow.pending_bit in Stable.
   rewrite F,Stable. exact Bit. }
 destruct (PipelineSeipLeak.readonly _ _ _ _ L E N T K A W) as [M S0].
 split;[intro X;exact (proj2 (proj1 M X) Z)|intro X;exact (proj2 (proj1 S0 X) Z)].
Qed.
End Trace.
End PipelineSeipStaged.
