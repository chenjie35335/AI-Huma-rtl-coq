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

From Huma Require Import HumaDutPipelineSeipGrant.
Module PipelineSeipZicsr.
Import PipelineSeipRv32 CsrNormalImmediate.
Definition agrees s j st x n :=
 uses (fst(s j)) st x n=true -> (4<=?LoadHistory.funct3 x)=false ->
 Z.testbit (CsrNormalIssue.operand (CsrNormalSlotHistory.source s j)) n =
 Z.testbit (CsrNormalData.arg st) n.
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
Hypothesis V:LoadDecode.accepted st=true.
Hypothesis Legal:CsrPathRequest.legal old x=true.
Lemma fresh n: agrees s j st x n -> PipelineSeipReplay.software s j n=sets old st x n.
Proof.
 intro Y. pose proof (PipelineSeipGrant.gate _ _ _ _ L E N G B V Legal n) as U.
 destruct (PipelineSeipGrant.packet _ _ _ _ L E N G B) as (_&_&Q&O0).
 fold i old x st in U. fold i x ex in Q,O0. unfold PipelineSeipReplay.software,sets.
 rewrite U. destruct (uses old st x n) eqn:M;[|reflexivity].
 unfold PipelineSeipReplay.apply. fold ex. rewrite Q,O0.
 assert (F:Z.testbit (PipelineSeipGrant.source s j x) n=operand st x n).
 { unfold operand,PipelineSeipGrant.source,source.
   destruct (4<=?LoadHistory.funct3 x) eqn:F;[reflexivity|exact (Y M F)]. }
 rewrite F. reflexivity.
Qed.
Hypothesis W:compatible env s j i.
Lemma low n:n=1 \/ n=5 -> agrees s j st x n -> ok env s j n.
Proof.
 intros D Y. unfold ok,PipelineSeipFull.observed_bit. fold i old x st.
 pose proof (PipelineSeipGrant.terminal env s j G) as T. fold old i in T.
 rewrite T,Nat.eqb_refl,(proj2 (Z.eqb_neq n 9) ltac:(lia)). exact (fresh n Y).
Qed.
Lemma high : (flag (env j) 6=false -> agrees s j st x 9) ->
 (ok env s j 9 <-> (flag (env j) 6=true -> flag (env j) 5=sets old st x 9)).
Proof.
 intro Y. unfold ok,PipelineSeipFull.observed_bit. fold i old x st.
 pose proof (PipelineSeipGrant.terminal env s j G) as T. fold old i in T.
 rewrite T,Nat.eqb_refl,Z.eqb_refl.
 pose proof (PipelineSeipMasked.high _ _ _ _ L E) as P.
 rewrite <-(P),(PipelineSeipReplay.value _ _ _ _ L E 9 ltac:(auto)).
 destruct (flag (env j) 6);[tauto|].
 rewrite (fresh 9 (Y eq_refl)). intuition discriminate.
Qed.
Theorem masks :
 agrees s j st x 1 -> agrees s j st x 5 ->
 (flag (env j) 6=false -> agrees s j st x 9) ->
 let P:=(flag (env j) 6=true -> flag (env j) 5=sets old st x 9) in
 (PhysicalEvent.passes st 37 <-> P) /\ (PhysicalEvent.passes st 51 <-> P).
Proof.
 intros A C D P. destruct (PipelineSeipRv32.exact _ _ _ _ L E W) as [M R]. fold st in M,R.
 rewrite M,R,(high D). unfold P. pose proof (low _ (or_introl eq_refl) A).
 pose proof (low _ (or_intror eq_refl) C). tauto.
Qed.
Theorem immediate :
 (4<=?LoadHistory.funct3 x)=true ->
 let P:=(flag (env j) 6=true -> flag (env j) 5=sets old st x 9) in
 (PhysicalEvent.passes st 37 <-> P) /\ (PhysicalEvent.passes st 51 <-> P).
Proof. intro H. apply masks;unfold agrees;intros;congruence. Qed.
End Trace.
End PipelineSeipZicsr.
