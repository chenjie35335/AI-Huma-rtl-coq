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

Module PipelineSeipAddress.
Import Sequential PhysicalEvent CsrRoute.
Definition stale (s:nat->IFF) j :=
 let h:=CsrNormalHistory.last s j in
 exists q,(h<q<j)%nat /\ CsrPathLink.unflushed s h q /\ CsrPathProgress.interrupted (fst(s q)).
Definition target x a := CsrPathRequest.candidate x=true /\ bitSlice x 20 32=a.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst (s (S j)).
Let old:=fst (s j).
Let i:=Slots.slot (env (S j)).
Let x:=MatchReplay.dispatched s j i.
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Lemma reference a: BankRef.enabled st a=true -> target (fetch env s j i) a.
Proof.
 intro R. unfold BankRef.enabled in R.
 apply andb_true_iff in R as [R Code]. apply andb_true_iff in R as [Acc Addr]. apply Z.eqb_eq in Addr.
 pose proof (StoreRetirement.active _ _ _ _ L E) as A.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (LoadFetch.fetch _ _ _ _ L A) as X. fold st i in X. rewrite Acc in X.
 pose proof (CsrNormalImmediate.writes _ Code) as Y. rewrite LoadHistory.canonical in Y.
 rewrite (CsrPathField.address d st H Y A Acc) in Addr.
 assert (J:word st 209152=fetch env s j i).
 { rewrite X. unfold st,i. rewrite (FetchLine.previous _ _ _ _ _ L (proj1 (Slots.on_trace _ _ _ _ L))),
     (instruction _ _ _ _ _ (DutEdge.previous _ _ _ _ L) (proj1 (Slots.on_trace _ _ _ _ L))). reflexivity. }
 unfold target. rewrite <-J. exact (conj (proj2 (CsrPathRequest.code _) Y) Addr).
Qed.
Lemma grant : CsrPathRoute.grant old i=true ->
 CsrPathRequest.candidate x=true /\ 
 ((CsrPathRequest.write x=true /\ bitSlice x 20 32=word old 235494) \/ stale s j).
Proof.
 intro G. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (CsrPathCommit.positive _ _ _ _ L E) as NZ.
 pose proof (CsrPathHead.grant _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E) as Gr.
 fold old in Gr. pose proof G as D. rewrite Gr,!andb_true_iff,Z.eqb_eq,negb_true_iff in D.
 destruct D as [[K T] V].
 split;[exact (proj1 (CsrPathClassHistory.decoded _ _ _ _ _ L E K))|].
 destruct (CsrPathProgress.hazard _ _ _ _ P NZ V) as [R|U];[left|now right].
 pose proof (CsrPathSerialLive.issue _ _ _ _ _ L E (fun _ _=>R)) as X.
 pose proof (CsrPathAllocation.sound _ _ _ _ _ L E T
    (CsrPathClassHistory.routed _ _ _ _ _ L E X)) as Q.
 destruct (CsrPathWindow.latest _ _ _ _ P NZ V) as [B Y].
 destruct (Q K _ (conj B (or_intror R))) as (_&_&F).
 pose proof (CsrPathLink.issue _ _ _ _ _ _ P B F) as Z.
 unfold CsrNormalHistory.packet in Y. rewrite Y in Z. split;[exact (eq_sym Z)|].
 destruct F as (_&_&_&Addr).
 exact (eq_trans (eq_sym Addr) (CsrPathRoute.issued _ _ _ _ L E G)).
Qed.
Theorem actual a : terminal st i=true -> CsrReadonly.write old a=true ->
 target x a /\ CsrPathRequest.write x=true \/
 (CsrPathRequest.candidate x=true /\ stale s j).
Proof.
 intros T W. pose proof (CsrPathRoute.dut _ _ _ _ L E a) as D.
 fold old st i in D. rewrite T,W in D. symmetry in D.
 apply andb_true_iff in D as [G V]. apply Z.eqb_eq in V.
 destruct (grant G) as [C [[P A]|U]].
 - left. exact (conj (conj C (eq_trans A V)) P).
 - right. exact (conj C U).
Qed.
End Trace.
End PipelineSeipAddress.
