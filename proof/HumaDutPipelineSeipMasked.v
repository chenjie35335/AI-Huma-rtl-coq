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

From Huma Require Import HumaDutPipelineSeipReplay.
Module PipelineSeipMasked.
Import PhysicalEvent CsrRoute CsrPathWrite.
Definition unchanged (s:nat->IFF) j n := PipelineSeipReplay.software s j n=Z.testbit (word (fst(s j)) 235487) n.
Definition agrees env s j i :=
 RobSpan.count (fst(s j))=S i ->
 unchanged s j 1 /\ unchanged s j 5 /\
 CsrPathCommand.previous env s (S j)=CsrPathCommand.previous env s j.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let i:=Slots.slot (env (S j)).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Lemma high :
 (if flag (env j) 6 then flag (env j) 5
  else Z.testbit (pending old (word old 235487)) 9)=CsrPathCommand.previous env s (S j).
Proof.
 pose proof (proj2 (proj1 (proj2 E))) as M. change (sfind 2 (env j)=value 1 1) in M.
 assert (P:flag (env j) 2=true) by (unfold flag,word;rewrite M;reflexivity).
 rewrite PipelineSeipOrigin.step. unfold CsrPathCommand.event. rewrite P,seip.
 destruct (flag (env j) 6);[reflexivity|].
 pose proof (CsrPathCommit.soft _ _ _ _ L E) as W. fold old in W. rewrite <-W.
 unfold CsrPathCommit.software. destruct (CsrPathCommand.accepts s j 0x344);reflexivity.
Qed.
Lemma observed: (terminal st i=true -> CsrNormalMasks.check37 (env j) old st i) <->
 (terminal st i=true ->
 CsrPathBits.triple (PipelineSeipReplay.software s j 1) (PipelineSeipReplay.software s j 5) (CsrPathCommand.previous env s (S j)) =
 CsrNormalAlias.value37 st).
Proof.
 assert (F:terminal st i=true ->
   (CsrNormalMasks.check37 (env j) old st i <->
    CsrPathBits.triple (PipelineSeipReplay.software s j 1) (PipelineSeipReplay.software s j 5) (CsrPathCommand.previous env s (S j)) =
    CsrNormalAlias.value37 st)).
 { intro T. pose proof (CsrPathZicsr.compare _ _ _ _ L T) as H.
   fold st old i in H. rewrite H,high.
   set (x:=pending old (word old 235487)).
   change (CsrNormalInject.packed x (CsrPathCommand.previous env s (S j))) with
    (CsrPathBits.triple (Z.testbit x 1) (Z.testbit x 5) (CsrPathCommand.previous env s (S j))).
   unfold x,old. rewrite (PipelineSeipReplay.value _ _ _ _ L E 1 ltac:(auto)),
                         (PipelineSeipReplay.value _ _ _ _ L E 5 ltac:(auto)). reflexivity. }
 split;intros P T;[apply (proj1 (F T))|apply (proj2 (F T))];exact (P T).
Qed.
Lemma quiet : BankRef.enabled st 0x344=false -> BankRef.enabled st 0x144=false ->
 (CsrNormalMasks.check37 (env j) old st i <-> agrees env s j i).
Proof.
 intros M S0. assert (V:CsrNormalMasks.check37 (env j) old st i <->
   (terminal st i=true -> CsrNormalMasks.check37 (env j) old st i)).
 { split;[tauto|]. intro H. destruct (terminal st i) eqn:T;[exact (H eq_refl)|].
   unfold CsrNormalMasks.check37,CsrNormalMasks.active37. rewrite T,M,S0. discriminate. }
 rewrite V,observed. unfold CsrNormalAlias.value37. rewrite M,S0.
 pose proof (proj1 (IrqSample.captured _ _ _ _ L)) as P. fold old st in P.
 rewrite P,CsrPathBits.soft,CsrPathBits.unique.
 pose proof (CsrPathExact.terminal_iff _ _ _ _ L E) as Q. fold old st i in Q. rewrite Q.
 assert (Z:Z.testbit (word old 235487) 9=CsrPathCommand.previous env s j).
 { pose proof (CsrPathCommit.positive _ _ _ _ L E) as N.
   destruct j;[contradiction|exact (CsrPathCommand.history _ _ _ _ (DutEdge.previous _ _ _ _ L))]. }
 rewrite Z. reflexivity.
Qed.
Theorem local_case : ~PipelineSeipOff.update (Sequential.fetch env s j i) 0x344 ->
 ~PipelineSeipOff.update (Sequential.fetch env s j i) 0x144 ->
 (passes st 37 <-> agrees env s j i) /\ (passes st 51 <-> agrees env s j i).
Proof.
 intros M S0.
 assert (A:forall a, ~PipelineSeipOff.update (Sequential.fetch env s j i) a -> BankRef.enabled st a=false).
 { intros a N. destruct (BankRef.enabled st a) eqn:X;[|reflexivity].
   exact (False_rect _ (N (PipelineSeipOff.checker _ _ _ _ L E a X))). }
 pose proof (CsrPathZicsr.aliases _ _ _ _ L (StoreRetirement.active _ _ _ _ L E)) as B.
 fold st old i in B. rewrite (proj1 B),(proj2 B),(quiet (A _ M) (A _ S0)). tauto.
Qed.
End Trace.
End PipelineSeipMasked.
