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
Module PipelineSeipImmediate.
Import PipelineSeipReference PipelineSeipRv32 CsrNormalImmediate.
Lemma high st x : (4<=?LoadHistory.funct3 x)=true -> operand st x 9=false.
Proof.
 intro J. unfold operand,CsrNormalImmediate.source,zimm. rewrite J.
 pose proof (bitSlice_bounds 15 20 x) as V. change (0<=bitSlice x 15 20<2^5) in V.
 rewrite <- (Z.mod_small _ _ V),Z.mod_pow2_bits_high by lia. reflexivity.
Qed.
Lemma configured old st x :
 CsrPathRequest.legal old x=true -> LoadDecode.accepted st=true ->
 CsrPathRequest.write x=true -> (4<=?LoadHistory.funct3 x)=true ->
 sets old st x 9 =
 (if (bitSlice x 20 32=?0x344) && (LoadHistory.funct3 x=?5)
  then false else Z.testbit (word old 235487) 9).
Proof.
 intros K V W J. pose proof (proj1 (andb_prop _ _ K)) as C.
 apply CsrPathRequest.code in C. destruct (CsrNormalImmediate.instruction _ C) as [_ D].
 unfold sets,uses,on_address,command. rewrite V,K,W,(high _ _ J).
 destruct (bitSlice x 20 32=?0x144) eqn:S0.
 - apply Z.eqb_eq in S0. rewrite S0. reflexivity.
 - destruct (bitSlice x 20 32=?0x344);[|reflexivity].
   revert J. destruct D as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];intro J;try discriminate J;
     destruct (Z.testbit (word old 235487) 9);reflexivity.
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
Hypothesis F:PipelineSeipIssued.fired env s j.
Hypothesis V:LoadDecode.accepted st=true.
Hypothesis K:CsrPathRequest.legal old x=true.
Definition permits:=
 flag (env j) 6=true -> flag (env j) 5=
  (if (bitSlice x 20 32=?0x344) && (LoadHistory.funct3 x=?5)
   then false else CsrPathCommand.previous env s j).
Theorem immediate : CsrPathRequest.write x=true -> (4<=?LoadHistory.funct3 x)=true -> compatible env s j i ->
 (PhysicalEvent.passes st 37 <-> permits) /\ (PhysicalEvent.passes st 51 <-> permits).
Proof.
 intros W J H. destruct (PipelineSeipIssued.accepted _ _ _ _ L E N (proj1 (andb_prop _ _ K)) W F) as [G B].
 pose proof (PipelineSeipZicsr.immediate _ _ _ _ L E N G B V K H J) as R.
 cbv zeta in R. fold i old st x in R. rewrite (configured _ _ _ K V W J) in R.
 assert (T:Z.testbit (word old 235487) 9=CsrPathCommand.previous env s j).
 { pose proof (CsrPathCommit.positive _ _ _ _ L E) as P.
   destruct j;[contradiction|exact (CsrPathCommand.history _ _ _ _ (DutEdge.previous _ _ _ _ L))]. }
 rewrite T in R. exact R.
Qed.
Theorem csrrwi : LoadHistory.funct3 x=5 ->
 (PhysicalEvent.passes st 37 <-> permits) /\ (PhysicalEvent.passes st 51 <-> permits).
Proof.
 intro C. apply immediate.
 - unfold CsrPathRequest.write. rewrite C. reflexivity.
 - rewrite C. reflexivity.
 - intros [n [_ A]]. fold i old st x in A.
 unfold reads,command in A. rewrite C in A. change ((bitSlice 5 0 2=?2) || (bitSlice 5 0 2=?3)) with false in A. rewrite andb_false_r in A. discriminate.
Qed.
End Trace.
End PipelineSeipImmediate.
