From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutStqStaRequest.

From Huma Require Import HumaDutStqStaHistory HumaDutStqStaStage HumaDutStqStaFields.
From Huma Require Import HumaDutNpcDeepStaTlbLane.
From Huma Require Import HumaDutStqFastTypeQBPayload
 HumaDutStqFastTypeQBPayloadAge HumaDutStqFastTypeQBPayloadRoutes HumaDutStqFastTypeQBSingleControl
 HumaDutStqFastTypeQBSingleUnique HumaDutStqFastTypeQBSingleClosed HumaDutStqFastTypeQPlain
 HumaDutFrontRetired HumaDutNpcDeepStaTlbStore HumaDutMatchPath.
From Huma Require Import HumaDutStqFastTypeQBPayloadReady HumaDutStqFastTypeQBPayloadValid
 HumaDutStqFastTypeQBPayloadFault HumaDutStqStaResult HumaDutNpcDeepStaTlbMode HumaDutSqNextControl HumaDutEdge HumaDutStqUpdate.
From Huma Require Import HumaDutNpcDeepStaTlbFinished HumaDutNpcDeepStaTlbOrigin HumaDutNpcDeepStaTlbRouteVA
 HumaDutNpcDeepStaTlbCompete HumaDutNpcDeepStaTlbOpen HumaDutNpcDeepStaTlbRank HumaDutNpcDeepStaTlbDirect HumaDutPriority HumaDutStqFastTypeQIdentity HumaDutFrame HumaDutStqFastTypeQBPort
 HumaDutStqFastTypeQBTarget HumaDutStqWrite HumaDutStq HumaDutBus.
From Huma Require Import HumaDutNpcDeepLoadTlbClass HumaDutNpcDeepStaTlbPeek HumaDutNpcDeepStaTlbOwner HumaDutNpcDeepStaTlbPins
 HumaDutNpcDeepTagUnited HumaDutStqFastTypeQRProof HumaDutStqFastTypeQRing HumaDutStqFastTypeQBWidthHistory
 HumaDutStqFastTypeQIssue HumaDutWbRobEnqueue HumaDutWbRobEdge HumaDutRobDoneHistory HumaDutStqFastTypeQOrigin.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutEdge HumaDutStqStaMode HumaDutStqProtocol HumaDutLoadHistory
 HumaDutGprOrigin HumaDutGprOriginMatch HumaDutSlots HumaDutStqStaStage
 HumaDutPipelineStoreReport HumaDutPipelineSv32Store HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge
 HumaDutNpcDeepStaTlbMap HumaDutNpcDeepStaTlbStore HumaDutNpcDeepStaTlbRecord
 HumaDutNpcDeepStaTlbWitness HumaDutNpcDeepStaTlbLookup HumaDutNpcDeepStaTlbStable HumaDutNpcDeepStaTlbLane
 HumaDutPriority HumaDutStqFastTypeQNoA HumaDutIrqWinner HumaDutPipelineAddress
 HumaDutPipelineStoreStall HumaDutStqStaWitness HumaDutCsrEvent.
Import NpcDeepStaTlbLane.
From Huma Require Import HumaDutNpcDeepLdIqClash HumaDutNpcDeepLdState HumaDutNpcDeepLdKeep
 HumaDutNpcDeepLdIssue HumaDutCsrPathIqLoadPending HumaDutNpcDeepLdWindow HumaDutNpcDeepTagUnited HumaDutFrontRetired
 HumaDutRobDonePhysical HumaDutRobDoneAllocation HumaDutWbRobRetained HumaDutStqFastTypeQPlain
 HumaDutStqFastTypeQOrigin HumaDutStqFastTypeQLink HumaDutWbRobEnqueue HumaDutLdOwnerOrigin
 HumaDutNpc HumaDutLdOwnerRead HumaDutMatchPath.
From Huma Require Import HumaDutStqFastTypeQBalance HumaDutStqFastTypeQFree HumaDutStqFastTypeQIssue
 HumaDutStqFastTypeQRank HumaDutStqFastTypeQOwned HumaDutStqFastTypeQRWindow HumaDutStqFastTypeQRInventory
 HumaDutStqFastTypeQRReady HumaDutStqFastTypeQRProof HumaDutStqFastTypeQRAll HumaDutStqFastTypeQAck
 HumaDutStqFastTypeQIdentity HumaDutStqFastTypeQRing HumaDutSqCursor HumaDutRobDoneCapacity HumaDutRobDoneHistory
 HumaDutRobDoneEnqueue HumaDutStqFastTypeQBTrace HumaDutStqTrace.
From Huma Require Import HumaDutNpcDeepStaTlbDone HumaDutNpcDeepStaTlbRank
 HumaDutStqFastTypeQBPayloadFault HumaDutMemReadyStore.
From Huma Require Import HumaDutSqNextWb.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdEnable.

From Huma Require Import HumaDutStqFastTypeQExact.

From Huma Require Import HumaDutStqFastTypeQPendingTools.
From Huma Require Import HumaDutStqFastTypeQPendingOne.

From Huma Require Import HumaDutStqFastTypeQExact.

From Huma Require Import HumaDutNpcDeepJalFront.

From Huma Require Import HumaDutMatchPath.

From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqStaFields HumaDutStqDataIssue.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge HumaDutStqStaResult HumaDutStqProtocol
 HumaDutLoadHistory.
From Huma Require Import HumaDutStqFastTypeQBPayloadRoutes.

From Huma Require Import HumaDutStqFastTypeQBReceipt HumaDutStqFastTypeQBPayloadFault
 HumaDutStqFastTypeQBPayloadNotify HumaDutStqFastTypeQBPayloadReady.
From Huma Require Import HumaDutStqFastTypeQBUnited.
From Huma Require Import HumaDutStqFastTypeQBFNotify HumaDutStqFastTypeQBDDecoded HumaDutStqFastTypeQBSuccess HumaDutStqFastTypeQBSingleClosed HumaDutStqFastTypeQBSingleControl HumaDutStqFastTypeQBSource HumaDutStqFastTypeQBDelivered HumaDutStqFastTypeQBPayloadValid.
From Huma Require Import HumaDutMemReadyPermit HumaDutMemReadyRing HumaDutMemReadyDone
 HumaDutMemReadyFinal HumaDutMemReady HumaDutContNextGate HumaDutContNextHistory HumaDutStqCommit
 HumaDutModeEvent HumaDutEdgeRetire HumaDutExistence HumaDutContinuation HumaDutEnvironment
 HumaDutStqFastTypeQBFReplay HumaDutStqFastTypeQBPayloadSeen HumaDutStqFastTypeQWalk
 HumaDutStqFastTypeQOpClass HumaDutStqFastTypeNormal HumaDutStqFastTypeQPlain HumaDutStq
 HumaDutGprOriginCommit HumaDutGprOriginLink HumaDutSharedIssue HumaDutSqNextReplay
 HumaDutSqNextControl HumaDutExLoadRetire HumaDutMatchReplay HumaDutStqDataHit HumaStore.
From Huma Require Import HumaDutPipelineExtend HumaDutStqUpdate.
From Huma Require Import HumaDutPipelineStoreResidual HumaDutPipelineStoreGenerationFf
 HumaDutPipelineStoreGenerationMux HumaDutPipelineRobGeneration HumaDutLdOwnerOrigin
 HumaDutStqFastTypeQBPaidResident HumaDutWbRobGeneration.

From Huma Require Import HumaDutPipelineDrobFlag HumaDutPipelineStqDirect HumaDutStqFastTypeQIdHistory
 HumaDutNpcDeepStaTlbArray HumaDutMemReadyQueue HumaDutStqArray HumaDutStqFastTypeQBTrace
 HumaDutWbRobGeneration HumaDutStqFastTypeQExact HumaDutStqFastTypeQIssue HumaDutPipelineStoreGenerationFf.
From Huma Require Import HumaDutWbRobOwner.
Local Opaque StqArray.array.
Module PipelineDrobStaFlag.
Import Frame StqFastTypeQBPayload StqFastTypeQBPayloadAge NpcDeepStaTlbCompete.
Lemma read init env s t l:DutTrace.legal init env s t -> (l<3)%nat ->
 let st:=fst(s t) in
 PipelineDrobFlag.read st (NpcDeepStaTlbPins.destination (NpcDeepStaTlbOwner.lane_at l))=
 PipelineStoreGenerationFf.stored st (slot st l).
Proof.
 intros L I st. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
 destruct (NpcDeepStaTlbArray.read _ _ _ (NpcDeepStaTlbPeek.routes _ I) _ _ H U) as [Q V]. fold st in Q,V.
 pose proof (MemReadyQueue.fields _ Q) as K. unfold MemReadyQueue.layout in K. rewrite !andb_true_iff in K.
 pose proof (StqArray.field_value st _ 37 14 1 1 Q (proj2 K) ltac:(lia) ltac:(lia)) as Y.
 rewrite <-V in Y. destruct l as [|[|[|l]]];[exact Y|exact Y|exact Y|lia].
Qed.
Lemma writer init env s j n a t l m :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 WbRobGeneration.origin env s j n a m -> (S a<t<j)%nat -> (l<3)%nat -> request (fst(s t)) l ->
 Bus.pick (fst(s t)) 7 (NpcDeepStaTlbPins.rob (NpcDeepStaTlbOwner.lane_at l))=Z.of_nat n ->
 let q:=slot (fst(s t)) l in
 0<=q<64 /\ StqFastTypeQExact.writer (fst(s(S a))) q m /\
 (forall k,(S a<k<t)%nat -> SqNextControl.fresh (fst(s k)) q=false).
Proof.
 intros J N O U I V Id.
 pose proof (proj1 O) as C. pose proof (proj1 (proj2 (WbRobGeneration.held _ _ _ _ _ _ O))) as Bound.
 pose proof (proj1 (proj2 (proj1 (proj1 (WbRobGeneration.packet _ _ _ _ _ _ _ J O))))) as B.
 unfold WbRobOwner.allocated in B.
 set (q:=slot (fst(s t)) l).
 assert (M:StqFastTypeQIdentity.stored (fst(s t)) q=Z.of_nat n).
 { rewrite (NpcDeepStaTlbPeek.tag _ _ _ _ _ (MatchPath.earlier _ _ _ _ t J ltac:(lia)) I) in Id.
   destruct l as [|[|[|l]]];[exact Id|exact Id|exact Id|lia]. }
 pose proof (MatchPath.earlier _ _ _ _ t J ltac:(lia)) as D.
 destruct (Frame.at_edge _ _ _ _ D) as [d H].
 assert (Q:0<=q<64).
 { assert (P:StqFastTypeQBTarget.valid_p (port l)).
   { destruct StqFastTypeQBTarget.pins as [P [R T]].
     destruct l as [|[|[|l]]];[exact P|exact R|exact T|lia]. }
   exact (proj1 (StqWrite.full _ _ H _ 6 ltac:(lia) (proj1 P))). }
 pose proof (contains _ _ _ _ H Q I V eq_refl) as C0.
 destruct (proj1 (decoder _ _ (port l) _ H Q ltac:(destruct l as [|[|[|l]]];[now left|now right;left|now right;right|lia])) C0) as [W _].
 assert (X:NpcDeepStaTlbOrigin.detail env s t (slot (fst(s t)) l)
             (StqStaRequest.request_at env s t (NpcDeepStaTlbLane.path_at l))).
 { destruct l as [|[|[|l]]].
   - exact (NpcDeepStaTlbOrigin.chosen_detail _ _ _ _ D StqFastTypeQBPort.t0 (or_introl eq_refl) W).
   - exact (NpcDeepStaTlbOrigin.chosen_detail _ _ _ _ D StqFastTypeQBPort.t1 (or_intror (or_introl eq_refl)) W).
   - exact (NpcDeepStaTlbOrigin.chosen_detail _ _ _ _ D StqFastTypeQBPort.t2 (or_intror (or_intror eq_refl)) W).
   - lia. }
 fold q in X |- *.
 assert (Fresh:exists h,(S a<=h<t)%nat /\ SqNextControl.fresh (fst(s h)) q=true).
 { destruct X as [[_ [F [[Live Pf] _]]]|(z&A&S0&G&_)].
   - pose proof (proj1 (proj1 (proj2 C) t ltac:(lia))) as R.
     pose proof (NpcDeepStaTlbOpen.opened _ _ _ t q D ltac:(intros u k T;apply N;lia)
       ltac:(lia) R Q Live Pf F) as K.
     destruct (PipelineStqDirect.age _ _ _ _ _ _ _ _ _ J N Bound O U Q K M) as (u&b&T&Time&Writer&_).
     exists u. split;[lia|]. destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ u D ltac:(lia))) as [du Hu].
     apply (proj2 (StqFastTypeQExact.every _ _ Hu _ Q)). exists b. split;[exact Writer|].
     intros r Wr. exact (StqFastTypeQExact.unique _ _ _ _ Writer Wr).
   - destruct (NpcDeepStaTlbRouteVA.hit _ _ _ _ _ _ D A S0 G) as [P Y].
     destruct t as [|t];[lia|].
     destruct (NpcDeepStaTlbDirect.origin _ _ _ _ _ _ t _ _ J N B ltac:(lia) Q P Y M)
      as (_&u&k&[r [_ [_ [_ [Range Ship]]]]]&Age&Tgt&Slot).
     destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ (S u) J ltac:(lia))) as [f H0].
     exists (S u). split;[lia|]. rewrite <-Slot.
     exact (proj2 (proj2 (proj2 (proj2 (StqFastTypeQIssue.issue _ _ _ _ H0 Range Ship))))). }
 destruct (StqFastTypeQIdHistory.history _ _ _ (S a) t q D ltac:(lia) Q)
    as [[Hold _]|(u&b&Time&Writer&Eq&Hold)].
 { destruct Fresh as (h&T&F). rewrite (Hold h T) in F. discriminate. }
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ u D ltac:(lia))) as [du Hu].
 assert (Target:WbRobEnqueue.targets (fst(s u)) n b) by exact (conj (proj1 Writer) (eq_trans (eq_sym Eq) M)).
 assert (Same:u=S a).
 { destruct (Nat.eq_dec u (S a));[assumption|].
   pose proof (proj2 (proj2 C) u ltac:(lia)) as Clear.
   rewrite (proj1 (WbRobEnqueue.selected _ _ _ _ Hu Bound Target)) in Clear. discriminate. }
 subst u. pose proof (WbRobEnqueue.same _ _ _ _ _ Hu Target (proj2 O)) as Same. subst b.
 exact (conj Q (conj Writer Hold)).
Qed.
Lemma agree init env s j n a t l m :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 WbRobGeneration.origin env s j n a m -> (S a<t<j)%nat -> (l<3)%nat -> request (fst(s t)) l ->
 Bus.pick (fst(s t)) 7 (NpcDeepStaTlbPins.rob (NpcDeepStaTlbOwner.lane_at l))=Z.of_nat n ->
 PipelineDrobFlag.read (fst(s t)) (NpcDeepStaTlbPins.destination (NpcDeepStaTlbOwner.lane_at l))=
 snd (LdOwnerOrigin.assigned (fst(s(S a))) m).
Proof.
 intros J N O U I V Id.
 rewrite (read _ _ _ _ _ (MatchPath.earlier _ _ _ _ t J ltac:(lia)) I).
 destruct (writer _ _ _ _ _ _ _ _ _ J N O U I V Id) as (Q&Writer&Hold).
 set (q:=slot (fst(s t)) l) in *.
 pose proof (MatchPath.earlier _ _ _ _ t J ltac:(lia)) as D.
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ (S a) D ltac:(lia))) as [du Hu].
 assert (R:SqNextControl.fresh (fst(s(S a))) q=true).
 { apply (proj2 (StqFastTypeQExact.every _ _ Hu _ Q)). exists m. split;[exact Writer|].
   intros r Wr. exact (StqFastTypeQExact.unique _ _ _ _ Writer Wr). }
 destruct (PipelineStoreGenerationMux.dispatched _ _ Hu q Q R) as (b&Wr&Mux).
 rewrite (StqFastTypeQExact.unique _ _ _ _ Wr Writer) in Mux.
 assert (Y:forall k,(S a<k<=t)%nat -> PipelineStoreGenerationFf.stored (fst(s k)) q=snd (LdOwnerOrigin.assigned (fst(s(S a))) m)).
 { intros k [K T]. induction K as [|k K IH].
   - rewrite (PipelineStoreGenerationFf.capture _ _ _ _ _ (MatchPath.earlier _ _ _ _ (S(S a)) D T) Q),R. exact Mux.
   - rewrite (PipelineStoreGenerationFf.capture _ _ _ _ _ (MatchPath.earlier _ _ _ _ (S k) D T) Q),(Hold k ltac:(lia)).
     apply IH;lia. }
 exact (Y t ltac:(lia)).
Qed.
End PipelineDrobStaFlag.

