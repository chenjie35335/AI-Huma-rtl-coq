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
Module PipelineSeipRoute.
Import Sequential NormalBank PhysicalEvent CsrRoute PipelineSeipPassive.
Lemma nonwrite x : CsrPathRequest.candidate x=false -> CsrRead.nonwrite x.
Proof.
 intro B. assert (N:~CsrPathField.kind x).
 { intro K. rewrite (proj2 (CsrPathRequest.code x) K) in B. discriminate. }
 unfold CsrRead.nonwrite,CsrRead.modifies_only,CsrPathField.kind in *.
 cbn [In] in *. tauto.
Qed.
Lemma opcode x : x mod 128<>115 -> CsrPathRequest.candidate x=false.
Proof.
 intro P. destruct (CsrPathRequest.candidate x) eqn:B;[|reflexivity].
 apply CsrPathRequest.code in B. unfold CsrPathField.kind in B.
 rewrite <- (NormalBank.low x) in P. cbn [In] in B. exfalso. apply P.
 destruct B as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity.
Qed.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst (s (S j)).
Let old:=fst (s j).
Let i:=Slots.slot (env (S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Lemma machine :
 CsrPathRequest.candidate (MatchReplay.dispatched s j i)=false ->
 RobSpan.count old=S i -> idle old.
Proof.
 intros V T. pose proof (CsrPathHead.grant _ _ _ _ _ L (proj1 (Slots.on_trace _ _ _ _ L)) E) as G.
 fold i old in G. unfold CsrPathRoute.grant in G. rewrite T,Nat.eqb_refl in G.
 destruct (RobFlags.kind old i=?7) eqn:K.
 - apply Z.eqb_eq in K. pose proof (proj1 (CsrPathClassHistory.decoded _ _ _ _ _ L E K)) as D.
   change (CsrPathRequest.candidate (MatchReplay.dispatched s j i)=true) in D. congruence.
 - change (Grant.access old && flag old 235497=false) in G. apply andb_false_iff in G. exact G.
Qed.
Lemma local_passive :
 (RobSpan.count old=S i -> CsrPathRequest.candidate (MatchReplay.dispatched s j i)=false) ->
 (LoadDecode.accepted st=true -> CsrPathRequest.candidate (fetch env s j i)=false) ->
 quiet env s j i.
Proof.
 intros M R. split;[intro T;exact (machine (M T) T)|intro A;exact (nonwrite _ (R A))].
Qed.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Lemma fetch_only :
 CsrPathRequest.candidate (fetch env s j i)=false -> quiet env s j i.
Proof.
 intro F. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (FrontRetired.history _ _ _ _ P N) as H.
 pose proof (FrontRetired.active _ _ _ _ L E H) as R.
 apply local_passive;[|intro;exact F]. intro.
 rewrite (proj1 (FrontRetired.exact_word _ _ _ _ i P R)). exact F.
Qed.
Hypothesis X:CsrPathRequest.candidate x=false.
Lemma route : quiet env s j i.
Proof.
 apply fetch_only. pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as B.
 fold i x in B. rewrite <-B. exact X.
Qed.
Theorem exact n : scope n ->
 (passes st n <-> ((n=37%nat \/ n=51%nat) -> ~PipelineSeipFailure.incident env s j i)).
Proof.
 intro Y. rewrite <- (PipelineSeipFailure.known _ _ _ _ _ (DutEdge.previous _ _ _ _ L)
   (PipelineSeipFailure.positive _ _ _ _ L E)),<-KnownMismatch.seip_iff.
 exact (PipelineSeipPassive.bank _ _ _ _ L E route n Y).
Qed.
Theorem held : (RobSpan.count old=S i -> PipelineSeipContinuous.held env j) ->
 forall n,scope n -> passes st n.
Proof. exact (PipelineSeipPassive.stable _ _ _ _ L E route). Qed.
End Trace.
End PipelineSeipRoute.
