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
Module NpcDeepStaTlbDirect.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge.
Lemma origin init env s j n a m q p:
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 WbRobEdge.replaced (fst(s a)) n=true -> (0<a<=m /\ S m<=j)%nat ->
 0<=q<64 -> StqStaStage.member_port p -> StqStaReplay.hit env s (S m) q p=true ->
 StqFastTypeQIdentity.stored (fst(s(S m))) q=Z.of_nat n ->
 trigger env s m p /\ exists t k,StqFastTypeQBWidthHistory.routed env s m p t k /\
 (a<=S t<m)%nat /\ WbRobEnqueue.targets (fst(s(S t))) n k /\
 StqFastTypeQLink.lane (fst(s(S t))) k=q.
Proof.
 intros L N B M Q P H D.
 pose proof (MatchPath.earlier _ _ _ _ (S m) L ltac:(lia)) as Lm.
 destruct (Frame.at_edge _ _ _ _ Lm) as [d Hm].
 rewrite <- (raw _ _ _ Hm Q) in D.
 unfold StqStaReplay.hit in H. cbv zeta in H. rewrite !andb_true_iff,!Z.eqb_eq in H.
 destruct H as [[[V X] R] _].
 pose proof (address _ _ _ m p Lm P V) as T. destruct T as [G Z].
 cbn [StqStaReplay.replay] in X,R. rewrite G,Z in X,R. rewrite D in R.

 pose proof (DutEdge.previous _ _ _ _ Lm) as O.
 destruct (StqFastTypeQBWidthAccepted.exists_route _ _ _ m _ O ltac:(lia) P Z) as (t&k&Y).
 pose proof Y as [z [_ [_ [[U _] [K S0]]]]].
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ (S t) L ltac:(lia))) as [f J].
 destruct (StqFastTypeQBWidthTags.read _ _ _ J K) as [C W].
 assert (A:StqFastTypeQLink.lane (fst(s(S t))) k=q).
 { exact (eq_trans (eq_sym C) (eq_trans (eq_sym (StqFastTypeQBWidthTags.field _ _ _ _ _ _ _ StqFastTypeQBWidthRow.Slot O P Y)) X)). }
 assert (E:RobDispatch.index (fst(s(S t))) k=Z.of_nat n).
 { exact (eq_trans (eq_sym W) (eq_trans (eq_sym (StqFastTypeQBWidthTags.field _ _ _ _ _ _ _ StqFastTypeQBWidthRow.RobId O P Y)) R)). }
 pose proof (FrontRetired.pending _ _ _ _ L N) as F.
 assert (T0:(a<=S t)%nat).
 { destruct (le_lt_dec a (S t)) as [B0|B0];[exact B0|exfalso].
   destruct (StqFastTypeQBSingleClosed.prior _ _ _ _ t k m p n a
       L ltac:(lia) ltac:(lia) N F P G Y E B) as (r&h&R0&X0&v&w&I0&A1).
   destruct v as [|v];[lia|].
   pose proof (WbRobRetained.prefix _ _ _ _ r L ltac:(lia)) as O0.
   assert (N0:StqFastTypeQPlain.no_atomic s r) by (intros x y M2;apply N;lia).
   pose proof (StqFastTypeQBSingleClosed.history _ _ _ _ O0 N0 (FrontRetired.pending _ _ _ _ O0 N0) h (S t) k X0) as Fresh.
   destruct (StqFastTypeQBSingleUnique.actual _ _ _ _ _ _ _ v w O0 N0 X0 Fresh ltac:(lia) A1) as (P0&T1&u&V0&Y0).
   assert (u=t) by lia. subst u.
   exact (StqFastTypeQBSingleUnique.once _ _ _ _ _ v m w p O ltac:(lia) P0 T1 P Y0 Y). }
 split;[exact (conj G Z)|]. exists t,k. split;[exact Y|]. split;[lia|].
 exact (conj (conj (proj1 (StqFastTypeQIssue.issue _ _ _ _ J K S0)) E) A).
Qed.
Lemma only init env s j i a b m q p:
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j -> span env s j i a b ->
 (a<=m /\ S m<j)%nat -> 0<=q<64 -> StqStaStage.member_port p ->
 StqStaReplay.hit env s (S m) q p=true ->
 StqFastTypeQIdentity.stored (fst(s(S m))) q=rob s j i -> q=qid s j i.
Proof.
 intros L N B M Q P H D.
 pose proof (proj1 (proj2 B)) as A0.
 destruct (origin _ _ _ _ _ _ m q p L N (proj1 (proj2 (proj1 B))) ltac:(lia) Q P H D)
  as (_&t&k&Y&U&Tgt&A).
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ (S t) L ltac:(lia))) as [f J].
 pose proof (StqFastTypeQBPaidResident.location _ _ _ _ _ _ _ L (proj1 B)) as L0.
 assert (Age:S t=a).
 { destruct (Nat.eq_dec (S t) a);[assumption|].
   pose proof (proj2 (proj2 (proj1 (proj1 B))) (S t) ltac:(lia)) as Clear.
   pose proof (proj1 (proj2 (proj2 (proj1 (proj2 (proj1 (proj1 B))) a ltac:(lia))))) as Bound.
   rewrite (proj1 (WbRobEnqueue.selected _ _ _ _ J Bound Tgt)) in Clear. discriminate. }
 subst a. pose proof (WbRobEnqueue.same _ _ _ k b J Tgt (proj2 L0)) as Eq. subst k.
 exact (eq_trans (eq_sym A) (eq_sym (proj2 (proj2 (proj2 (proj2 (proj2 (proj1 B)))))))).
Qed.
End NpcDeepStaTlbDirect.
