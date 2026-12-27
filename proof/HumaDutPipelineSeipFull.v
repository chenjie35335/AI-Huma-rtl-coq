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

Module PipelineSeipFull.
Import PhysicalEvent PipelineSeipReference.
Definition observed_bit (env:nat->State) (s:nat->IFF) (j i:nat) (n:Z) :=
 if Nat.eqb (RobSpan.count (fst(s j))) (S i) then
   if n=?9 then CsrPathCommand.previous env s (S j)
   else PipelineSeipReplay.software s j n
 else Z.testbit (word (fst(s j)) 235487) n.
Definition same env s j i n :=
 observed_bit env s j i n =
 update (fst(s j)) (fst(s(S j))) (Sequential.fetch env s j i) n.
Definition correct env s j i:=same env s j i 1 /\ same env s j i 5 /\ same env s j i 9.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let i:=Slots.slot (env (S j)).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Lemma sample :
 CsrNormalMasks.expect37 (env j) old st i =
 CsrPathBits.triple (observed_bit env s j i 1) (observed_bit env s j i 5) (observed_bit env s j i 9).
Proof.
 unfold CsrNormalMasks.expect37,observed_bit. fold old.
 assert (T:CsrRoute.terminal st i=Nat.eqb (RobSpan.count old) (S i)).
 { apply eq_true_iff_eq. rewrite Nat.eqb_eq. exact (CsrPathExact.terminal_iff _ _ _ _ L E). }
 rewrite <- T. destruct (CsrRoute.terminal st i);[|apply CsrPathBits.soft].
 pose proof (CsrPathWrite.programmed _ _ _ _ (DutEdge.previous _ _ _ _ L)) as D. fold old in D.
 unfold CsrNormalInject.mip. rewrite D.
 pose proof (PipelineSeipMasked.high _ _ _ _ L E) as G. fold old in G. rewrite G.
 set (y:=CsrPathWrite.pending old (word old 235487)).
 change (CsrNormalInject.packed y (CsrPathCommand.previous env s (S j))) with
  (CsrPathBits.triple (Z.testbit y 1) (Z.testbit y 5) (CsrPathCommand.previous env s (S j))).
 unfold y,old. rewrite (PipelineSeipReplay.value _ _ _ _ L E 1 ltac:(auto)),
   (PipelineSeipReplay.value _ _ _ _ L E 5 ltac:(auto)). reflexivity.
Qed.
Lemma check : CsrNormalMasks.check37 (env j) old st i <-> correct env s j i.
Proof.
 assert (R:CsrNormalMasks.check37 (env j) old st i <->
  CsrNormalMasks.expect37 (env j) old st i=CsrNormalAlias.value37 st).
 { split;[exact (CsrNormalMasks.resolve37 _ _ _ _ (proj1 (IrqSample.captured _ _ _ _ L)))|
    intros H _;exact H]. }
 pose proof (assembled _ _ _ _ L E) as A. fold old st i in A.
 rewrite R,sample,A,CsrPathBits.unique. reflexivity.
Qed.
Theorem exact :
 (passes st 37 <-> correct env s j i) /\ (passes st 51 <-> correct env s j i).
Proof.
 rewrite <-check. exact (CsrPathZicsr.aliases _ _ _ _ L (StoreRetirement.active _ _ _ _ L E)).
Qed.
End Trace.
End PipelineSeipFull.
