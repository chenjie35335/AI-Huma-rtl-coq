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

Module PipelineSeipReason.
Import PipelineSeipMasked CsrPathWrite.
Definition effect s j n :=
 PipelineSeipReplay.affects s j n=true /\
 let b:=Z.testbit (word (fst(s j)) 235487) n in
 PipelineSeipReplay.apply (CsrNormalHistory.packet s j) n b<>b.
Definition extra (env:nat->State) s j i :=
 RobSpan.count (fst(s j))=S i /\
 (effect s j 1 \/ effect s j 5 \/ (flag (env j) 6=false /\ effect s j 9)).
Lemma identity s j n: unchanged s j n <-> ~effect s j n.
Proof.
 unfold unchanged,effect,PipelineSeipReplay.software.
 destruct (PipelineSeipReplay.affects s j n).
 - split;[intros B [_ K];contradiction|]. intro Z. destruct (Bool.bool_dec
     (PipelineSeipReplay.apply (CsrNormalHistory.packet s j) n (Z.testbit (word (fst(s j)) 235487) n))
       (Z.testbit (word (fst(s j)) 235487) n)) as [E|E];[exact E|exact (False_rect _ (Z (conj eq_refl E)))].
 - intuition congruence.
Qed.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let i:=Slots.slot (env (S j)).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Lemma split_failure:
 agrees env s j i <-> ~PipelineSeipFailure.incident env s j i /\ ~extra env s j i.
Proof.
 rewrite <-(PipelineSeipFailure.known _ _ _ _ _ (DutEdge.previous _ _ _ _ L)
   (PipelineSeipFailure.positive _ _ _ _ L E)),<-KnownMismatch.seip_iff.
 unfold CsrPathExact.required,CsrPathExact.stable,agrees,extra.
 rewrite <- (PipelineSeipMasked.high _ _ _ _ L E).
 rewrite (PipelineSeipReplay.value _ _ _ _ L E 9 ltac:(auto)).
 assert (H:Z.testbit (word (fst(s j)) 235487) 9=CsrPathCommand.previous env s j).
 { pose proof (CsrPathCommit.positive _ _ _ _ L E) as P.
   destruct j;[contradiction|exact (CsrPathCommand.history _ _ _ _ (DutEdge.previous _ _ _ _ L))]. }
 rewrite <-H. rewrite !identity.
 destruct (flag (env j) 6).
 - intuition congruence.
 - rewrite (identity s j 9). intuition congruence.
Qed.
Theorem local_case :
 ~PipelineSeipOff.update (Sequential.fetch env s j i) 0x344 ->
 ~PipelineSeipOff.update (Sequential.fetch env s j i) 0x144 ->
 let clear:= ~PipelineSeipFailure.incident env s j i /\ ~extra env s j i in
 (PhysicalEvent.passes st 37 <-> clear) /\ (PhysicalEvent.passes st 51 <-> clear).
Proof.
 intros M S0 clear. unfold clear. rewrite <-split_failure.
 exact (PipelineSeipMasked.local_case _ _ _ _ L E M S0).
Qed.
Lemma writes n:effect s j n -> CsrReadonly.write old 0x344=true \/
 (n=1 /\ CsrReadonly.write old 0x144=true /\ Z.testbit (word old 235491) 1=true).
Proof.
 intros [A _]. unfold PipelineSeipReplay.affects in A.
 rewrite <-!(CsrPathCommand.address _ _ _ _ _ (DutEdge.previous _ _ _ _ L)
   (CsrPathCommit.positive _ _ _ _ L E)) in A.
 rewrite orb_true_iff,!andb_true_iff,Z.eqb_eq in A. fold old in A. tauto.
Qed.
Theorem victim :
 ~PipelineSeipOff.update (MatchReplay.dispatched s j i) 0x344 ->
 ~PipelineSeipOff.update (MatchReplay.dispatched s j i) 0x144 ->
 extra env s j i ->
 PipelineSeipPrior.past env s j 0x344 \/
 (effect s j 1 /\ Z.testbit (word old 235491) 1=true /\ PipelineSeipPrior.past env s j 0x144).
Proof.
 intros M S0 [C D].
 assert (T:CsrRoute.terminal st i=true) by exact (proj2 (CsrPathExact.terminal_iff _ _ _ _ L E) C).
 assert (P:forall a,~PipelineSeipOff.update (MatchReplay.dispatched s j i) a ->
  CsrReadonly.write old a=true -> PipelineSeipPrior.past env s j a).
 { intros a U W. destruct (PipelineSeipOff.hardware _ _ _ _ L E a T W) as [Y|Y];[contradiction|].
   exact (PipelineSeipPrior.previous _ _ _ _ L E a Y). }
 destruct D as [X|[X|[_ X]]].
 - destruct (writes _ X) as [W|[_ [W D]]];[left;exact (P _ M W)|].
   right. exact (conj X (conj D (P _ S0 W))).
 - destruct (writes _ X) as [W|[Y _]];[left;exact (P _ M W)|discriminate].
 - destruct (writes _ X) as [W|[Y _]];[left;exact (P _ M W)|discriminate].
Qed.
End Trace.
End PipelineSeipReason.
