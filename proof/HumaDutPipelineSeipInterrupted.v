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

Module PipelineSeipInterrupted.
Import PipelineSeipAddress PipelineSeipOff.
Lemma running init env s k : DutTrace.legal init env s k ->
 CsrPathWindow.keep (fst(s k))=true -> DutTrace.signal (env k) reset_n_id 1 1.
Proof.
 intros P V. apply andb_true_iff in V as [R _].
 destruct (MatchDecodeBus.reset _ _ _ _ P) as [d [H Y]].
 assert (On:MatchDecodeBus.powered (env k)=true).
 { unfold flag,word in R. rewrite (proj2 (Retire.reset_path _ _ _ H Y)) in R.
   destruct (MatchDecodeBus.powered (env k));[reflexivity|discriminate]. }
 destruct (RobCapacity.reset_value _ _ _ _ P) as [b B].
 destruct b;[exact B|]. destruct B as [_ M].
 change (sfind 2 (env k)=value 1 0) in M.
 unfold MatchDecodeBus.powered,flag,word in On. rewrite M in On. discriminate.
Qed.
Lemma original init env s q h :
 DutTrace.legal init env s (S q) ->
 Priority.event (env q) (env (S q)) (fst(s q)) O ->
 CsrPathWindow.live s h q -> CsrPathLink.unflushed s h q ->
 CsrNormalBuffer.issue (fst(s h))=true ->
 let x:=MatchReplay.dispatched s q O in
 CsrPathRequest.candidate x=true /\ CsrPathRequest.write x=true /\
 CsrPathLink.fields (CsrPathLink.src s h) x.
Proof.
 intros L E V R B x. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (CsrPathSerialLive.trace _ _ _ _ _ _ L E V R) as (K&u&p&G&row&[Z [_ Take]]&Put).
 pose proof (proj1 (CsrPathClassHistory.decoded _ _ _ _ _ L E K)) as X.
 assert (F:CsrPathLink.fields (CsrPathLink.src s h) x).
 { refine (proj2 (PipelineSeipPacket.single _ _ _ _ _ _ L E K (conj V (or_intror R)) X _)).
   intros t m A. destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ P A G) as [<- <-].
   apply (GprIqDispatch.select _ _ _ _ _ _ _ P A
     (proj2 (CsrPathClassHistory.decoded _ _ _ _ _ L E K) _ _ A)).
   exists row,0%nat. split;[exact Z|]. split;[lia|]. split;[reflexivity|exact (conj Put Take)]. }
 exact (conj X (conj (eq_trans (eq_sym (CsrPathLink.issue _ _ _ _ _ _ P V F)) B) F)).
Qed.
Definition victim (env:nat->State) (s:nat->IFF) j a q:=
 (CsrNormalHistory.last s j<q<j)%nat /\
 Priority.event (env q) (env (S q)) (fst(s q)) O /\
 CsrPathProgress.interrupted (fst(s q)) /\
 update (MatchReplay.dispatched s q O) a /\
 CsrPathLink.fields (CsrNormalSlotHistory.source s j) (MatchReplay.dispatched s q O).
Theorem earlier init env s j a :
 DutTrace.legal init env s (S j) ->
 let i:=Slots.slot (env (S j)) in
 Priority.event (env j) (env (S j)) (fst(s j)) i ->
 pending s j i a -> exists q,victim env s j a q.
Proof.
 intros L i E (_&G&Addr&q&J&R&D).
 pose proof (CsrPathRoute.issued _ _ _ _ L E G) as Bus.
 pose proof (CsrPathLink.live_grant _ _ _ _ L E G) as (_&_&V&Y).
 destruct V as (T&B&F).
 pose proof (WbRobRetained.prefix _ _ _ _ (S q) L ltac:(lia)) as P.
 pose proof (DutEdge.previous _ _ _ _ P) as U.
 assert (Q:Priority.event (env q) (env (S q)) (fst(s q)) O).
 { split.
   - destruct (Nat.eq_dec (S q) j) as [->|N];[exact (proj1 (proj2 E))|].
     exact (running _ _ _ _ P (F (S q) ltac:(lia))).
   - split;[exact (running _ _ _ _ U (F q ltac:(lia)))|].
     destruct (Frame.at_edge _ _ _ _ U) as [d H].
     pose proof (proj1 (proj2 D)) as W. unfold flag in W. apply Z.eqb_eq in W.
     unfold EdgeRetire.rob_valid. rewrite (NpcRob.flush_mask _ _ H ltac:(lia)). reflexivity. }
 assert (V:CsrPathWindow.live s (CsrNormalHistory.last s j) q).
 { split;[lia|]. split;[exact B|]. intros k K. apply F;lia. }
 destruct (original _ _ _ _ _ P Q V R Y) as (X&W&Z).
 exists q. split;[exact J|]. split;[exact Q|]. split;[exact D|].
 split;[|exact Z]. split;[split;[exact X|]|exact W].
 exact (eq_trans (eq_sym (proj2 (proj2 (proj2 Z)))) (eq_trans Bus Addr)).
Qed.
End PipelineSeipInterrupted.
