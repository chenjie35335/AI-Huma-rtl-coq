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
From Huma Require Import HumaDutStqFastTypeQBWidthHistory HumaDutStqFastTypeQBWidthRow
 HumaDutStqFastTypeQBWidthTags HumaDutStqFastTypeQBWidthAccepted HumaDutStqFastTypeQBSingleUnique
 HumaDutStqFastTypeQBSingleClosed HumaDutStqFastTypeQBPaidResident HumaDutStqFastTypeQIssue
 HumaDutRobDoneDispatch HumaDutStqStaFields HumaDutStqDataHit HumaDutStqStaStage HumaDutStqFastTypeQIdentity HumaDutWbRobEdge.
From Huma Require Import HumaDutStqFastTypeQBTrace HumaDutStqFastTypeQExact HumaDutStqFastTypeQIdOr
 HumaDutSqNextControl HumaDutNpcDeepStaTlbDirect.
From Huma Require Import HumaDutNpcDeepStaTlbOnce HumaDutNpcDeepStaTlbGo
 HumaDutStqFastTypeQBPayloadValid HumaDutStqFastTypeQBPayloadSeen HumaDutStqFastTypeQBPayloadReady
 HumaDutStqFastTypeQBPayloadFault HumaDutStqFastTypeQBSuccess HumaDutStqFastTypeQBSource
 HumaDutStqFastTypeQPendingTools HumaDutSqNextWb HumaDutSqWbd HumaDutStqStaResult HumaDutStqUpdate.
Module NpcDeepStaTlbDone.
Import StqFastTypeQBTrace StqFastTypeQIdentity StqFastTypeQBPayloadValid StqFastTypeQBPayloadFault
 StqFastTypeQPendingTools NpcDeepStaTlbOnce.
Local Opaque StqStaReplay.winner StqUpdate.port_at.
Section Queue.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat) (q:Z) (a b:nat).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQPlain.no_atomic s j.
Hypothesis Q:0<=q<64.
Hypothesis G:generation env s j q a b.
Lemma clean t:(a<t<j)%nat -> SqNextControl.fresh (fst(s t)) q=false.
Proof. intro T. exact (proj2 (proj2 (proj2 (proj2 G) t ltac:(lia))) (proj1 T)). Qed.
Lemma sent r v:(a<r<j)%nat -> StqStaResult.returned env s r q=Some v ->
 exists u p,(a<u<=r)%nat /\ StqStaReplay.winner env s u q=Some p.
Proof.
 intros T Y. pose proof (MatchPath.earlier _ _ _ _ r L ltac:(lia)) as K.
 destruct (StqFastTypeQBSource.response _ _ _ _ _ _ K Q Y) as [A|Z].
 - pose proof (proj1 (StqFastTypeQBPayloadValid.step _ _ _ a q (MatchPath.earlier _ _ _ _ (S a) L ltac:(lia)) Q)) as X.
   unfold more in X. rewrite (allocated _ _ _ _ _ _ _ L Q G) in X.
   assert (D:forall t,(a<t<r)%nat -> available (fst(s(S t))) q 21=
      (available (fst(s t)) q 21 || present (StqStaReplay.winner env s t q))).
   { intros t U. rewrite (proj1 (StqFastTypeQBPayloadValid.step _ _ _ t q (MatchPath.earlier _ _ _ _ (S t) L ltac:(lia)) Q)).
     unfold more. rewrite (clean t ltac:(lia)),(sta_route _ _ _ _ q (MatchPath.earlier _ _ _ _ t L ltac:(lia)) Q). reflexivity. }
   destruct (proj1 (StqFastTypeQBPayloadSeen.accumulated (fun t=>StqStaReplay.winner env s t q)
       (fun t=>available (fst(s t)) q 21) a r ltac:(lia) X D) A) as (u&p&U&P).
   exists u,p. split;[lia|exact P].
 - destruct (StqStaReplay.winner env s r q) as [p|] eqn:F;[|contradiction].
   exists r,p. split;[lia|exact F].
Qed.
Lemma holds r v:(a<r<j)%nat -> StqStaResult.returned env s r q=Some v -> physical (fst(s j)) q=true.
Proof.
 intros T H. destruct (sent _ _ T H) as (u&p&U&E).
 assert (D:forall m,(r<m<=j)%nat -> physical (fst(s m)) q=true).
 { intros m [M B]. revert B. induction M as [|m M IH];intro B.
   - pose proof (MatchPath.earlier _ _ _ _ (S r) L B) as F.
     rewrite (proj2 (StqFastTypeQBPayloadFault.step _ _ _ _ _ F Q)). unfold done.
     rewrite (clean r ltac:(lia)),(StqFastTypeQBPayloadReady.receipt _ _ _ _ _ (DutEdge.previous _ _ _ _ F) Q),H. reflexivity.
   - pose proof (MatchPath.earlier _ _ _ _ (S m) L B) as F.
     rewrite (proj2 (StqFastTypeQBPayloadFault.step _ _ _ _ _ F Q)). unfold done.
     rewrite (clean m ltac:(lia)),(sta_route _ _ _ _ _ (DutEdge.previous _ _ _ _ F) Q),
       (once _ _ _ _ _ _ _ L N Q G u m p ltac:(lia) ltac:(lia) E),
       (IH ltac:(lia)),orb_true_r. reflexivity. }
 exact (D j ltac:(lia)).
Qed.
Theorem required:fault (fst(s j)) q=false -> physical (fst(s j)) q=false -> SqWbd.wbd (fst(s j)) q=false.
Proof.
 intros F P. pose proof (proj1 G) as J. pose proof (allocated _ _ _ _ _ _ _ L Q G) as A.
 assert (X:forall t,(a<t<=j)%nat -> fault (fst(s t)) q=false ->
   SqWbd.wbd (fst(s t)) q=false).
 { intros t [T U]. revert T U. induction t as [|t IH];intros T U V;[lia|].
   pose proof (MatchPath.earlier _ _ _ _ (S t) L U) as K.
   rewrite (proj1 (SqNextWb.on_trace _ _ _ _ _ K Q)). unfold SqNextWb.live.
   destruct (Nat.eq_dec t a) as [->|B];[rewrite A,andb_false_r;reflexivity|].
   rewrite (proj1 (StqFastTypeQBPayloadFault.step _ _ _ _ _ K Q)) in V. unfold StqFastTypeQBPayloadFault.set in V.
   rewrite (clean t ltac:(lia)),orb_false_iff in V. rewrite (IH ltac:(lia) ltac:(lia) (proj2 V)).
   destruct (SqNextWb.completed (fst(s t)) q) eqn:C;[|rewrite andb_false_r;reflexivity].
   pose proof (DutEdge.previous _ _ _ _ K) as D. destruct (Frame.at_edge _ _ _ _ D) as [d H].
   destruct (StqFastTypeQBSuccess.earlier _ _ _ t a q D Q ltac:(lia) A (proj2 V)
      (or_introl (NpcDeepStaTlbGo.notified _ _ H q Q C))) as (r&v&W&Y).
   rewrite (holds r v ltac:(lia) Y) in P. discriminate. }
 exact (X j ltac:(lia) F).
Qed.
End Queue.
End NpcDeepStaTlbDone.
