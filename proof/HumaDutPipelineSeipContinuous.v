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

From Huma Require Import HumaDutPipelineSeipFailure HumaDutRobDoneCommit HumaDutRobDoneCapacity.
Module PipelineSeipContinuous.
Import Sequential NormalBank PhysicalEvent CsrRoute.
Definition held (env:nat->State) j :=
 flag (env j) 6=true ->
 flag (env (Nat.pred j)) 6=true /\ flag (env j) 5=flag (env (Nat.pred j)) 5.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst (s (S j)).
Let old:=fst (s j).
Let i:=Slots.slot (env (S j)).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Lemma powered : flag (env (Nat.pred j)) 2=true.
Proof.
 pose proof (PipelineSeipFailure.positive _ _ _ _ L E) as T.
 destruct j as [|t];[lia|].
 destruct (RobCapacity.reset_value _ _ _ _ (DutEdge.previous _ _ _ _ (DutEdge.previous _ _ _ _ L))) as [b R].
 destruct b.
 - change (flag (env t) 2=true). destruct R as [_ R].
   change (sfind 2 (env t)=value 1 1) in R. unfold flag,word. rewrite R. reflexivity.
 - exact (False_rect _ (RobCommit.after_reset_or_flush _ _ _ _ _ L (or_introl R) E)).
Qed.
Lemma previous : flag (env (Nat.pred j)) 6=true ->
 CsrPathCommand.previous env s j=flag (env (Nat.pred j)) 5.
Proof.
 pose proof powered as P. pose proof (PipelineSeipFailure.positive _ _ _ _ L E) as T.
 destruct j as [|t];[lia|]. cbn [Nat.pred] in *. intro V.
 rewrite PipelineSeipOrigin.step,PipelineSeipOrigin.line,P,V. reflexivity.
Qed.
Lemma stable : held env j -> CsrPathExact.stable env s j.
Proof. intros H V. destruct (H V) as [P B]. rewrite (previous P). exact B. Qed.
Lemma ordinary : common old st i (fetch env s j i) ->
 (RobSpan.count old=S i -> held env j) -> passes st 37 /\ passes st 51.
Proof.
 intros C H. destruct (CsrPathExact.masks _ _ _ _ L E C) as [M S0].
 fold st i in M,S0. rewrite M,S0. split;intro T;exact (stable (H T)).
Qed.
Lemma interrupt : CsrIrq.taken old=true -> held env j -> passes st 37 /\ passes st 51.
Proof.
 intros T H. destruct (TrapNextSeip.irq_iff _ _ _ _ L (StoreRetirement.active _ _ _ _ L E) T) as [M S0].
 fold st old in M,S0. rewrite M,S0. split;apply (proj2 (CsrPathExact.previous_iff _ _ _ _ L E));exact (stable H).
Qed.
Theorem commit : held env j ->
 (CsrPathCommit.required env s j i <->
  (RobSpan.count old=S i -> flag (env j) 6=true -> PipelineSeipOrigin.effective s j=true ->
  flag (env j) 5=PipelineSeipOrigin.write (CsrNormalHistory.packet s j))).
Proof.
 intro H. unfold CsrPathCommit.required. fold old. rewrite PipelineSeipFailure.source.
 destruct (PipelineSeipOrigin.effective s j).
 - split;[intros K T V _;apply K;assumption|intros K T V;apply K;auto].
 - split;[intros K T V P;discriminate|intros _ _;exact (stable H)].
Qed.
End Trace.
End PipelineSeipContinuous.
