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
From Huma Require Import HumaDutPipelineStoreResidual HumaDutStqFastTypeQBSingleMiss
 HumaDutStqWrite HumaDutStqFastTypeQBTarget HumaDutStqFastTypeQBChoice HumaDutStqFastTypeQBPort
 HumaDutStqStaTrMux HumaDutStqStaTrRows HumaDutNpcDeepStaTlbOnce
 HumaDutNpcDeepStaTlbOrigin.
From Huma Require Import HumaDutStqFastTypeQBPayloadValid HumaDutStqFastTypeQBPayloadSeen HumaDutStqFastTypeQBSuccess HumaDutNpcDeepStaTlbOnce HumaDutSqNextControl.
Module PipelineDiagStaPrior.
Import StqWrite StqFastTypeQBTarget StqFastTypeQBChoice StqFastTypeQBPort StqFastTypeQBPayload StqFastTypeQBPayloadFault StqFastTypeQBPayloadValid.
Lemma blocked init env s t q :
 DutTrace.legal init env s t -> 0<=q<64 ->
 available (fst(s t)) q 21=false -> StqStaReplay.winner env s t q=None ->
 miss (fst(s t)) q=false.
Proof.
 intros L Q PA Idle. destruct (miss (fst(s t)) q) eqn:Miss;[exfalso|reflexivity].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (StqFastTypeQBSingleMiss.either _ _ H _ Q (or_introl Miss)) as V.
 assert (D:forall b,(b=t0 \/ b=t1 \/ b=t2) -> flag_of (fst (s t)) (hit (final b) (StqStaTrRows.gates q))=true ->
   False).
 { intros b B E. assert (P:final b=p0 \/ final b=p1 \/ final b=p2)
     by (destruct B as [-> | [-> | -> ]];[left|right;left|right;right];reflexivity).
   destruct (decode _ _ _ _ H Q P E) as [M R]. destruct (NpcDeepStaTlbOrigin.chosen_detail _ _ _ _ L b B M) as [[X _]|(l&I&S&Tag&_)].
   - rewrite R in X. exact (Bool.diff_true_false (eq_trans (eq_sym X) PA)).
   - rewrite R in Tag. exact (StqFastTypeQBSource.immediate _ _ _ _ _ _ L I S Tag Idle). }
 unfold StqStaTrMux.pick in V.
 destruct (flag_of _ (StqStaTrRows.h2 _)) eqn:T2;[exact (D t2 (or_intror (or_intror eq_refl)) T2)|].
 destruct (flag_of _ (StqStaTrRows.h1 _)) eqn:T1;[exact (D t1 (or_intror (or_introl eq_refl)) T1)|].
 destruct (flag_of _ (StqStaTrRows.h0 _)) eqn:T0;[exact (D t0 (or_introl eq_refl) T0)|contradiction].
Qed.
Local Opaque StqStaReplay.winner.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat) (q:Z) (a b:nat).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis Q:0<=q<64.
Hypothesis G:StqFastTypeQBTrace.generation env s j q a b.
Lemma already r:(a<r<=j)%nat -> available (fst(s r)) q 21=true ->
 exists u p,(a<u<r)%nat /\ StqStaReplay.winner env s u q=Some p.
Proof.
 intros T A.
 pose proof (proj1 (StqFastTypeQBPayloadValid.step _ _ _ a q (MatchPath.earlier _ _ _ _ (S a) L ltac:(lia)) Q)) as X.
   unfold more in X. rewrite (NpcDeepStaTlbOnce.allocated _ _ _ _ _ _ _ L Q G) in X.
   assert (D:forall t,(a<t<r)%nat -> available (fst(s(S t))) q 21=
      (available (fst(s t)) q 21 || present (StqStaReplay.winner env s t q))).
   { intros t U. rewrite (proj1 (StqFastTypeQBPayloadValid.step _ _ _ t q (MatchPath.earlier _ _ _ _ (S t) L ltac:(lia)) Q)).
     unfold more. rewrite (NpcDeepStaTlbDone.clean _ _ _ _ _ _ G t ltac:(lia)),(sta_route _ _ _ _ q (MatchPath.earlier _ _ _ _ t L ltac:(lia)) Q). reflexivity. }
   destruct (proj1 (StqFastTypeQBPayloadSeen.accumulated (fun t=>StqStaReplay.winner env s t q)
       (fun t=>available (fst(s t)) q 21) a r ltac:(lia) X D) A) as (u&p&U&P).
 exists u,p. exact (conj U P).
Qed.
Lemma before: StqFastTypeQPendingTools.pending (fst(s j)) q=true ->
 exists u p,(a<u<j)%nat /\ StqStaReplay.winner env s u q=Some p.
Proof.
 intro Pending. pose proof (proj1 G) as J.
 pose proof (NpcDeepStaTlbOnce.allocated _ _ _ _ _ _ _ L Q G) as Al.
 destruct (fault (fst(s j)) q) eqn:F.
 - assert (Miss:exists t,(a<t<j)%nat /\ miss (fst(s t)) q=true).
   { assert (Y:forall k,(a<k<=j)%nat -> fault (fst(s k)) q=true ->
       exists t,(a<t<k)%nat /\ miss (fst(s t)) q=true).
     { induction k as [|k IH];intros K W;[lia|].
       rewrite (proj1 (StqFastTypeQBPayloadFault.step _ _ _ _ _ (MatchPath.earlier _ _ _ _ (S k) L ltac:(lia)) Q)) in W.
       unfold StqFastTypeQBPayloadFault.set in W.
       destruct (Nat.eq_dec k a) as [->|U];[rewrite Al in W;discriminate|].
       destruct (SqNextControl.fresh (fst(s k)) q) eqn:Fr;[discriminate|]. apply orb_true_iff in W.
       destruct W as [W|W];[exists k;split;[lia|exact W]|].
       destruct (IH ltac:(lia) W) as (t&T&D). exists t. split;[lia|exact D]. }
     apply Y;auto;lia. }
   destruct Miss as (r&R&M).
   destruct (available (fst(s r)) q 21) eqn:Av.
   + destruct (already r ltac:(lia) Av) as (u&p&U&A).
     exists u,p. split;[lia|exact A].
   + destruct (StqStaReplay.winner env s r q) eqn:W;[eauto|].
     rewrite (blocked _ _ _ _ _ (MatchPath.earlier _ _ _ _ r L ltac:(lia)) Q Av W) in M. discriminate.
 - destruct (StqFastTypeQBSuccess.earlier _ _ _ _ _ _ L Q (proj2 J) Al F (or_introl Pending)) as (r&v&R&W).
   destruct (NpcDeepStaTlbDone.sent _ _ _ _ _ _ _ L Q G r v R W) as (u&p&U&A).
   exists u,p. split;[lia|exact A].
Qed.
End Trace.
End PipelineDiagStaPrior.
