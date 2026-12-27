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
From Huma Require Import HumaDutPipelineEventBefore HumaDutPipelineSeipRoute HumaDutPipelineSeipTop
 HumaDutPipelineStable HumaDutPipelineSeipDelta HumaDutCsrPathCommand HumaDutCsrSlots2
 HumaDutCsrSlots1 HumaDutCsrSlots3 HumaDutCsrSlots4 HumaDutCsrRoute HumaDutSeip.
Module PipelineSeipTerminal.
Import Bus PhysicalEvent.
Local Open Scope Z_scope.
Definition gap pins old i:=RobSpan.count old=S i /\ PipelineSeipTop.changed pins old.
Lemma terminal pins old i:PipelineEventBefore.terminal pins old i <-> ~gap pins old i.
Proof. unfold PipelineEventBefore.terminal,gap. rewrite <-PipelineSeipTop.stable. tauto. Qed.
Lemma decide pins old i:gap pins old i \/ ~gap pins old i.
Proof.
 unfold gap,PipelineSeipTop.changed.
 destruct (Nat.eq_dec (RobSpan.count old) (S i)),
 (Bool.bool_dec (flag pins 6) true),(Bool.bool_dec (flag pins 5) (Z.testbit (word old 235487) 9));tauto.
Qed.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Definition ordinary:=CsrPathRequest.candidate x=false /\ gap (env j) old i.
Lemma split_fields (csr:Prop):
 (if CsrPathRequest.candidate x then csr else PipelineEventBefore.terminal (env j) old i) <->
 ~ordinary /\ (CsrPathRequest.candidate x=true -> csr).
Proof.
 unfold ordinary. destruct (CsrPathRequest.candidate x);[intuition discriminate|].
 rewrite terminal. intuition discriminate.
Qed.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis X:CsrPathRequest.candidate x=false.
Let Q:=PipelineSeipRoute.route _ _ _ _ L E N X.
Lemma pair:
 (passes st 37 <-> ~ordinary) /\ (passes st 51 <-> ~ordinary).
Proof.
 pose proof (PipelineSeipPassive.masks _ _ _ _ L E Q) as M.
 rewrite (PipelineEventBefore.required _ _ _ _ L E),terminal in M.
 unfold ordinary. fold st old i in M. tauto.
Qed.
Theorem difference:
 Z.lxor (CsrRoute.sampled st i bank37) (word st 100545)=0x200 <-> ordinary.
Proof.
 pose proof (StoreRetirement.active _ _ _ _ L E) as A.
 pose proof (BankRead.quiet_fetch _ _ _ _ L A (PipelineSeipPassive.passive _ _ _ _ L Q)) as U.
 pose proof (PipelineSeipDelta.reference _ _ _ _ L E (BankRead.off st _ U) (BankRead.off st _ U)) as R.
 fold st in R. destruct (CsrRoute.terminal st i) eqn:T.
 - pose proof (PipelineSeipDelta.difference _ _ _ _ L E (PipelineSeipPassive.stopped _ _ _ _ L E Q T) R) as D.
   fold st i in D. rewrite D. unfold PipelineSeipDelta.delta. fold st. rewrite T,andb_true_l.
   pose proof (proj1 (CsrPathExact.terminal_iff _ _ _ _ L E) T) as Count. fold old i in Count.
   unfold ordinary,gap,PipelineSeipTop.changed.
   pose proof (PipelineSeipFailure.positive _ _ _ _ L E) as J.
   assert (B:Z.testbit (word old 235487) 9=CsrPathCommand.previous env s j).
   { unfold old. destruct j;[lia|]. exact (CsrPathCommand.history _ _ _ _ (DutEdge.previous _ _ _ _ L)). }
   rewrite B. destruct (flag (env j) 6),(flag (env j) 5),(CsrPathCommand.previous env s j);
    cbn [andb xorb];intuition discriminate.
 - change (Z.lxor (if CsrRoute.terminal st i then word st 232787 else word st 232774) (word st 100545)=0x200 <-> ordinary).
   rewrite T,R,Z.lxor_nilpotent. split;[discriminate|].
   intros [_ [C _]]. pose proof (proj2 (CsrPathExact.terminal_iff _ _ _ _ L E) C) as H.
   fold st i in H. congruence.
Qed.
End Step.
Section Failure.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Theorem failed:ordinary env s j ->
 ~passes st 37 /\ ~passes st 51 /\ ~PhysicalChecker.checked st.
Proof.
 intro D. destruct (pair _ _ _ _ L E N (proj1 D)) as [M S0].
 assert (B:~passes st 37) by (intro P;exact (proj1 M P D)).
 split;[exact B|]. split;[intro P;exact (proj1 S0 P D)|].
 intro C. exact (B (PipelineStable.checker_port _ 37 C ltac:(lia))).
Qed.
End Failure.

End PipelineSeipTerminal.
