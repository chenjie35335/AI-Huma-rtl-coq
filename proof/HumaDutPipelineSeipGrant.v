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

Module PipelineSeipGrant.
Import PipelineSeipReference CsrNormalImmediate.
Definition source s j x :=
 if 4<=? LoadHistory.funct3 x then zimm x else CsrNormalIssue.operand (CsrNormalSlotHistory.source s j).
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let i:=Slots.slot (env (S j)).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let x:=Sequential.fetch env s j i.
Let ex:=CsrNormalHistory.packet s j.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis G:CsrPathRoute.grant old i=true.
Hypothesis B:~PipelineSeipAddress.stale s j.
Lemma terminal:RobSpan.count old=S i.
Proof.
 pose proof G as F. unfold CsrPathRoute.grant in F. exact (proj1 (Nat.eqb_eq _ _) (proj1 (andb_prop _ _ F))).
Qed.
Lemma packet :
 CsrPathRequest.write x=true /\ word old 235494=bitSlice x 20 32 /\
 CsrNormalBuffer.op ex=command x /\ CsrNormalBuffer.src ex=source s j x.
Proof.
 pose proof (CsrPathLink.live_grant _ _ _ _ L E G) as (K&U&V&Y).
 pose proof (CsrPathHead.grant _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E) as Gr.
 pose proof G as T. fold old in Gr. rewrite Gr in T. apply andb_prop in T as [_ Valid].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (CsrPathCommit.positive _ _ _ _ L E) as J.
 destruct (CsrPathProgress.hazard _ _ _ _ P J Valid) as [R|F];[|contradiction].
 assert (I:i=O) by exact (proj1 (CsrPathHead.event _ _ _ _ _ L (proj1 (Slots.on_trace _ _ _ _ L)) E K)).
 assert (E0:Priority.event (env j) (env (S j)) old O) by (rewrite <-I;exact E).
 pose proof (FrontRetired.history _ _ _ _ P N) as H.
 pose proof (FrontRetired.active _ _ _ _ L E H) as A.
 pose proof (proj1 (FrontRetired.exact_word _ _ _ _ i P A)) as X. fold x in X.
 destruct (PipelineSeipInterrupted.original _ _ _ _ _ L E0 V R Y) as (_&W&C).
 rewrite <-I,X in W,C. split;[exact W|].
 destruct C as (Fn&Imm&Mode&Addr).
 assert (M:CsrReadonly.write old (word old 235494)=true).
 { pose proof (CsrPathRoute.dut _ _ _ _ L E (word old 235494)) as D.
   fold old st i in D. rewrite G,Z.eqb_refl in D. exact (proj2 (andb_prop _ _ D)). }
 destruct (CsrNormalIssue.trace _ _ _ _ _ L (StoreRetirement.active _ _ _ _ L E) M)
  as (_&_&A0&_&_&D&C0).
 destruct (CsrNormalHistory.past _ _ _ _ P J Valid) as (_&_&Q&O0&_).
 change (CsrNormalSlotHistory.source s j) with (CsrPathLink.src s (CsrNormalHistory.last s j)) in A0,D,C0.
 rewrite Fn in D. rewrite Mode,Imm in C0.
 exact (conj (eq_trans (eq_sym A0) Addr) (conj (eq_trans (eq_sym Q) D) (eq_trans (eq_sym O0) C0))).
Qed.
Hypothesis V:LoadDecode.accepted st=true.
Hypothesis Legal:CsrPathRequest.legal old x=true.
Lemma address a:CsrPathCommand.accepts s j a=on_address old st x a.
Proof.
 destruct packet as [W [A _]]. unfold on_address. rewrite V,Legal,W,<-A.
 pose proof (CsrPathRoute.dut _ _ _ _ L E a) as D. fold st old i in D.
 pose proof (proj2 (CsrPathExact.terminal_iff _ _ _ _ L E) terminal) as T. fold st i in T. rewrite G,T in D.
 rewrite <- (CsrPathCommand.address _ _ _ _ _ (DutEdge.previous _ _ _ _ L) (CsrPathCommit.positive _ _ _ _ L E)).
 exact D.
Qed.
Lemma gate n:PipelineSeipReplay.affects s j n=PipelineSeipRv32.uses old st x n.
Proof.
 unfold PipelineSeipReplay.affects,PipelineSeipRv32.uses.
 rewrite !address. unfold on_address. fold old. rewrite V,Legal,(proj1 packet). cbn [andb].
 destruct (bitSlice x 20 32=?0x144) eqn:A;[|now rewrite ?orb_false_r].
 apply Z.eqb_eq in A. rewrite A. reflexivity.
Qed.
End Trace.
End PipelineSeipGrant.
