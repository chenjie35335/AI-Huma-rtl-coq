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
Module PipelineSeipSurvivor.
Import CsrNormalBuffer CsrNormalHistory.
Definition free t:=flag t PhysicalGuard.running=true /\
 BankRead.grant t=false /\ bitSlice (word t 89888) 7 8<>1.
Definition outstanding (s:nat->IFF) j:=
 let h:=last s j in
 (h<j)%nat /\ issue (fst(s h))=true /\
 forall q,(h<=q<j)%nat -> free (fst(s q)).
Lemma live init env s j:DutTrace.legal init env s j -> j<>O ->
 (valid (fst (s j))=true <-> outstanding s j).
Proof.
 intros L NZ. unfold outstanding. set (h:=last s j).
 split.
 - intro V. destruct (CsrPathWindow.latest _ _ _ _ L NZ V) as [(T&F&U) W].
   unfold packet in W. fold h in T,F,U,W.
   split;[exact T|]. split;[exact W|]. intros q Q.
   pose proof (WbRobRetained.prefix _ _ _ _ q L ltac:(lia)) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [d H].
   destruct (andb_prop _ _ (U q Q)) as [R C]. apply negb_true_iff in C.
   rewrite (CsrPathProgress.cleared _ _ H),orb_false_iff,Z.eqb_neq in C.
   split;[exact R|]. split;[|exact (proj2 C)].
   destruct (Nat.eq_dec h q) as [<-|B].
   + pose proof (CsrPathSerialLive.executed _ _ H F) as G.
     unfold BankRead.grant. rewrite (TrapPriority.encoded _ _ H),G. unfold TrapPriority.select. rewrite CsrPathProgress.masked_zero. reflexivity.
   + assert (Z:CsrPathWindow.live s h q).
     { split;[lia|]. split;[exact F|]. intros y Y. apply U;lia. }
     rewrite (CsrPathWindow.persist _ _ _ _ _ P Z W),andb_true_r in C. exact (proj1 C).
 - intros (T&W&U). apply (CsrPathWindow.persist _ _ _ _ h L);[|exact W].
   split;[exact T|]. split.
   + destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ h L ltac:(lia))) as [d H].
     rewrite (CsrNormalRequest.enable _ _ H) in W. exact (proj1 (andb_prop _ _ W)).
   + intros q Q. destruct (U q Q) as (R&C&D).
     destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ q L ltac:(lia))) as [d H].
     unfold CsrPathWindow.keep. rewrite R,(CsrPathProgress.cleared _ _ H),C,(proj2 (Z.eqb_neq _ _) D).
     reflexivity.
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
Lemma decoded:RobFlags.kind old i=7.
Proof. exact (PipelineSeipRegister.decoded _ _ _ _ L E N T K A). Qed.
Lemma grant:CsrPathRoute.grant old i=true <-> outstanding s j.
Proof.
 pose proof (CsrPathHead.grant _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E) as G.
 fold old in G. rewrite G,decoded,T. exact (live _ _ _ _ (DutEdge.previous _ _ _ _ L) (CsrPathCommit.positive _ _ _ _ L E)).
Qed.
Lemma spill:outstanding s j -> PipelineSeipPrior.past env s j (idx (packet s j)).
Proof.
 intro R. pose proof (proj2 grant R) as G.
 destruct (PipelineSeipAddress.grant _ _ _ _ L E G) as [D [Y|Y]].
 - destruct Y as [B _]. change (CsrPathRequest.write (CsrPathRequest.instruction s j (fst(s j)) (Slots.slot (env(S j))))=true) in B. rewrite (PipelineSeipProgress.source _ _ _ _ L E N) in B.
   fold i in B. fold x in B. congruence.
 - apply (PipelineSeipPrior.previous _ _ _ _ L E). split;[exact D|]. split;[exact G|].
   split;[|exact Y].
   pose proof (DutEdge.previous _ _ _ _ L) as P.
   pose proof (CsrPathCommit.positive _ _ _ _ L E) as NZ.
   assert (V:=proj2 (live _ _ _ _ P NZ) R).
   destruct (CsrNormalHistory.past _ _ _ _ P NZ V) as (_&_&_&_&M). exact M.
Qed.
End Trace.
End PipelineSeipSurvivor.
