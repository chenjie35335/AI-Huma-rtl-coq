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

From Huma Require Import HumaDutPipelineSeipAddress HumaDutCsrNormalRequest
 HumaDutPclenDecode HumaDutCsrPathZicsr HumaDutPipelineSeipDelta.
Module PipelineSeipOff.
Import PipelineSeipAddress Sequential PhysicalEvent CsrRoute.
Lemma nonwrite x:CsrPathRequest.write x=false -> CsrRead.nonwrite x.
Proof.
 unfold CsrPathRequest.write,CsrNormalRequest.permits.
 rewrite !orb_false_iff,negb_false_iff,!Z.eqb_neq,Z.eqb_eq.
 intros [[A B] V]. split;[|intros _;exact V].
 rewrite <-(PclenDecode.upper x) in A,B.
 intros [Y|[Y|[]]];rewrite <-Y in A,B;[exact (A eq_refl)|exact (B eq_refl)].
Qed.
Definition update x a := target x a /\ CsrPathRequest.write x=true.
Definition pending s j i a :=
 CsrPathRequest.candidate (MatchReplay.dispatched s j i)=true /\
 CsrPathRoute.grant (fst (s j)) i=true /\ word (fst(s j)) 235494=a /\ stale s j.
Definition inactive s j i x a:=~update x a /\ ~pending s j i a.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst (s (S j)).
Let old:=fst (s j).
Let i:=Slots.slot (env (S j)).
Let x:=MatchReplay.dispatched s j i.
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Lemma checker a:BankRef.enabled st a=true -> update (fetch env s j i) a.
Proof.
 intro R. split;[exact (reference _ _ _ _ L E a R)|].
 destruct (CsrPathRequest.write (fetch env s j i)) eqn:W;[reflexivity|].
 assert (P:BankRead.passive st i).
 { unfold st,i. intro A. rewrite (FetchLine.previous _ _ _ _ _ L (proj1 (Slots.on_trace _ _ _ _ L))),
     (instruction _ _ _ _ _ (DutEdge.previous _ _ _ _ L) (proj1 (Slots.on_trace _ _ _ _ L))).
   exact (nonwrite _ W). }
 pose proof (StoreRetirement.active _ _ _ _ L E) as A.
 rewrite (BankRead.off st a (BankRead.quiet_fetch _ _ _ _ L A P)) in R. discriminate.
Qed.
Lemma hardware a: terminal st i=true -> CsrReadonly.write old a=true ->
 update x a \/ pending s j i a.
Proof.
 intros T W. destruct (actual _ _ _ _ L E a T W) as [D|[C Q]];[now left|].
 right. pose proof (CsrPathRoute.dut _ _ _ _ L E a) as D.
 fold old st i in D. rewrite T,W in D. symmetry in D.
 apply andb_true_iff in D as [G V]. apply Z.eqb_eq in V.
 exact (conj C (conj G (conj V Q))).
Qed.
Lemma skip a: inactive s j i x a -> ~update (fetch env s j i) a ->
 BankRef.enabled st a=false /\ (terminal st i=true -> CsrReadonly.write old a=false).
Proof.
 intros [D P] V. split.
 - destruct (BankRef.enabled st a) eqn:U;[exact (False_rect _ (V (checker _ U)))|reflexivity].
 - intro T. destruct (CsrReadonly.write old a) eqn:W;[|reflexivity].
   destruct (hardware _ T W) as [Y|Y];contradiction.
Qed.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Lemma disable a:inactive s j i x a ->
 BankRef.enabled st a=false /\ (terminal st i=true -> CsrReadonly.write old a=false).
Proof.
 intro D. apply skip;[exact D|]. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (FrontRetired.history _ _ _ _ P N) as H.
 pose proof (FrontRetired.active _ _ _ _ L E H) as R.
 rewrite <- (proj1 (FrontRetired.exact_word _ _ _ _ i P R)). exact (proj1 D).
Qed.
Theorem masks:inactive s j i x 0x344 -> inactive s j i x 0x144 ->
 (passes st 37 <-> CsrPathExact.required env s j i) /\ (passes st 51 <-> CsrPathExact.required env s j i).
Proof.
 intros D U. destruct (disable _ D) as [M W]. destruct (disable _ U) as [S0 R].
 pose proof (CsrPathCommit.quiet _ _ _ _ L E M S0 (fun T=>conj (W T) (R T))) as J.
 pose proof (CsrPathZicsr.aliases _ _ _ _ L (StoreRetirement.active _ _ _ _ L E)) as B.
 fold st old i in J,B. rewrite (proj1 B),(proj2 B),J.
 enough (Z:CsrPathCommit.required env s j i <-> CsrPathExact.required env s j i) by exact (conj Z Z).
 destruct (terminal st i) eqn:T.
 - exact (CsrPathCommit.passive _ _ _ _ L E (W eq_refl)).
 - assert (K:RobSpan.count old<>S i).
   { intro A. pose proof (proj2 (CsrPathExact.terminal_iff _ _ _ _ L E) A) as P. fold st i in P. congruence. }
   split;intros _ P;exact (False_rect _ (K P)).
Qed.
Theorem enable:inactive s j i x 0x304 -> inactive s j i x 0x104 ->
 passes st 38 /\ passes st 50.
Proof.
 intros D U. destruct (disable _ D) as [M W]. destruct (disable _ U) as [S0 R].
 pose proof (StoreRetirement.active _ _ _ _ L E) as A.
 pose proof (proj2 (CsrNormalMasks.transitions _ _ _ _ L A)) as Y. fold old st i in Y.
 pose proof (CsrAlias.aliases _ _ _ _ 38 50 L ltac:(right;left;reflexivity)) as Alias.
 change (passes st 38 <-> passes st 50) in Alias.
 enough (P:passes st 38) by exact (conj P (proj1 Alias P)).
 refine (CsrRoute.on_trace _ _ _ _ _ _ L pin38 ltac:(lia) (PhysicalCsr.transfer _ _ _ (Y _))).
 unfold CsrNormalMasks.check38,CsrNormalMasks.active38,CsrNormalInject.writes.
 rewrite M,S0. destruct (terminal st i) eqn:T;[rewrite (W eq_refl),(R eq_refl)|];discriminate.
Qed.
End Trace.
End PipelineSeipOff.
