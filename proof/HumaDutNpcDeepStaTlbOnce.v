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
Module NpcDeepStaTlbOnce.
Import StqFastTypeQBTrace StqFastTypeQIdentity StqFastTypeQBPayloadAge.

Section Queue.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat) (q:Z) (a b:nat).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQPlain.no_atomic s j.
Hypothesis Q:0<=q<64.
Hypothesis G:generation env s j q a b.
Lemma allocated:SqNextControl.fresh (fst(s a)) q=true.
Proof.
 destruct G as [A [W _]]. destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ a L ltac:(lia))) as [d H].
 apply (proj2 (StqFastTypeQExact.every _ _ H q Q)). exists b. split;[exact W|].
 intros k K. exact (StqFastTypeQExact.unique _ _ _ _ W K).
Qed.
Lemma owner t:(a<t<=j)%nat -> stored (fst(s t)) q=RobDispatch.index (fst(s a)) b.
Proof.
 intro X. pose proof allocated as F. destruct G as [A [W U]].
 revert X. induction t as [|t IH];intros X;[lia|].
 rewrite (capture _ _ _ _ _ (MatchPath.earlier _ _ _ _ (S t) L ltac:(lia)) Q).
 destruct (Nat.eq_dec t a) as [->|D].
 - destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ a L ltac:(lia))) as [d H].
   rewrite F. destruct (StqFastTypeQIdOr.dispatched _ _ _ H Q F) as (k&K&D0).
   rewrite (StqFastTypeQExact.unique _ _ _ _ K W) in D0. exact D0.
 - rewrite (proj2 (proj2 (U t ltac:(lia))) ltac:(lia)). apply IH;lia.
Qed.
Lemma launched m p:(a<=m /\ S m<=j)%nat -> StqStaReplay.winner env s (S m) q=Some p ->
 StqStaStage.member_port p /\ trigger env s m p /\ exists t,S t=a /\ StqFastTypeQBWidthHistory.routed env s m p t b.
Proof.
 intros M W. pose proof (proj1 G) as A. pose proof (proj1 (proj2 G)) as D.
 assert (H:StqStaStage.member_port p /\ StqStaReplay.hit env s (S m) q p=true).
 { unfold StqStaReplay.winner in W.
   repeat match type of W with context [if ?c then _ else _] => destruct c eqn:? end;
    inversion W;subst;(split;[unfold StqStaStage.member_port;cbn;auto|assumption]). }
 set (n:=Z.to_nat (RobDispatch.index (fst(s a)) b)).
 assert (T:WbRobEnqueue.targets (fst(s a)) n b).
 { split;[exact (proj1 D)|]. unfold n,RobDispatch.index. rewrite Z2Nat.id;[reflexivity|apply Z.mod_pos_bound;lia]. }
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ a L ltac:(lia))) as [d Ha].
 assert (R:(n<128)%nat) by (unfold n,RobDispatch.index;pose proof (Z.mod_pos_bound (Bus.word (fst(s a)) (nth b RobDispatch.destination 0)) 128 ltac:(lia));lia).
 destruct (NpcDeepStaTlbDirect.origin _ _ _ _ n a m q p L N (proj1 (WbRobEnqueue.selected _ _ _ _ Ha R T))
    ltac:(lia) Q (proj1 H) (proj2 H) (eq_trans (owner (S m) ltac:(lia)) (proj2 T))) as [E (t&k&X&Y&B&P)].
 assert (U:S t=a).
 { destruct (Nat.eq_dec (S t) a);[assumption|].
   destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ (S t) L ltac:(lia))) as [f J].
   destruct X as (z&_&_&_&K&B0).
   destruct (StqFastTypeQIssue.issue _ _ _ _ J K B0) as (_&_&_&_&F). rewrite P in F.
   rewrite (proj2 (proj2 (proj2 (proj2 G) (S t) ltac:(lia))) ltac:(lia)) in F. discriminate. }
 rewrite U in B. rewrite (WbRobEnqueue.same _ _ _ _ _ Ha B T) in X.
 split;[exact (proj1 H)|]. split;[exact E|]. exists t. exact (conj U X).
Qed.
Theorem once u v p:(a<u<v)%nat -> (v<=j)%nat ->
 StqStaReplay.winner env s u q=Some p -> StqStaReplay.winner env s v q=None.
Proof.
 intros A B E. destruct (StqStaReplay.winner env s v q) as [w|] eqn:F;[exfalso|reflexivity].
 destruct u as [|u],v as [|v];try lia.
 destruct (launched u p ltac:(lia) E) as (P&T&t&U&Y).
 destruct (launched v w ltac:(lia) F) as (V&_&r&R&X). assert (r=t) by lia. subst r.
 exact (StqFastTypeQBSingleUnique.once _ _ _ _ _ u v p w (MatchPath.earlier _ _ _ _ v L ltac:(lia))
    ltac:(lia) P T V Y X).
Qed.
End Queue.
End NpcDeepStaTlbOnce.
