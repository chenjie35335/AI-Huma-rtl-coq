From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained HumaDutRobDonePhysical.

From Huma Require Import HumaDutWbRobEnqueue HumaDutRobDoneHistory.

From Huma Require Import HumaDutRobDoneDispatch.

From Huma Require Import HumaDutNpcDeepLifeWindow HumaDutNpcDeepLifeWait HumaDutRobDoneSpan
 HumaDutRobDoneCapacity.

From Huma Require Import HumaDutStqFastTypeQRing HumaDutStqFastTypeQRAge HumaDutStqFastTypeQBOrder
 HumaDutStqFastTypeQBBirth.
From Huma Require Import HumaDutStqFastTypeQBPaidResident HumaDutStqFastTypeQBKeep
 HumaDutStqFastTypeQRAge HumaDutNpcDeepLifeWait HumaDutNpcDeepLifeWindow HumaDutStqFastTypeQRing
 HumaDutStqFastTypeQBBirth.
From Huma Require Import HumaDutWbRobEnqueue.
From Huma Require Import HumaDutCsrPathIqExit HumaDutCsrPathIqSurvive HumaDutCsrPathIqOrdered
 HumaDutRobDoneDispatch.
From Huma Require Import HumaDutCsrPathIqRetired HumaDutPipelineResident HumaDutCsrPathIqFault
 HumaDutCsrPathIqLoadResult HumaDutStateNextProducer HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutEdge HumaDutPriority HumaDutRobDoneProgress HumaDutRobDoneSpan
 HumaDutRobDonePhysical HumaDutRobDoneRecovery HumaDutRobDoneOccupancy.
Module NpcDeepLdIqLsuAge.
Import CsrPathIqRetired WbRobRetained.
Import StqFastTypeQBBirth StqFastTypeQBOrder StqFastTypeQRAge StqFastTypeQRing NpcDeepLifeWindow
 StqFastTypeQBPaidResident CsrPathIqOrdered.
Theorem prior_retirement init env s k i a b u m p n:
 DutTrace.legal init env s k ->
 frontier s k i -> branch env s k (RobPhysical.index (fst(s k)) i) u m ->
 younger a b u m -> (u<=p<=k)%nat -> branch env s p n a b -> predecessor env s k i a b.
Proof.
 intros L A G Y P0 [C [V X0]]. pose proof (proj1 (proj1 G)) as U.
 pose proof Y as Y0. unfold younger in Y0.
 assert (NN:n=Z.to_nat (RobDispatch.index (fst(s a)) b)) by lia.
 assert (D:0<=RobDispatch.index (fst(s a)) b<128) by (unfold RobDispatch.index;apply Z.mod_pos_bound;lia).
 assert (N:(n<128)%nat) by lia.
 assert (T:WbRobEnqueue.targets (fst(s a)) n b) by (split;[exact V|lia]).
 assert (Run:forall x,(a<=x<k)%nat -> NpcDeepLifeWindow.running env s x).
 { intros x X. destruct (Nat.lt_ge_cases x u) as [J|J].
   - destruct (proj1 (proj2 C) x ltac:(lia)) as (Power&Flush&_). exact (conj (StqFastTypeQBKeep.power _ Power) Flush).
   - destruct (proj1 (proj2 (proj1 G)) x ltac:(lia)) as (Power&Flush&_).
     exact (conj (StqFastTypeQBKeep.power _ Power) Flush). }
 assert (Hold:forall x,(a<x<k)%nat -> RobHistory.continuous env s a x n -> NpcDeepLifeWait.survives (fst(s x)) n).
 { intros x X G0. destruct (Nat.lt_ge_cases x u).
   - intros Flag z Z W.
     pose proof (PipelineResident.held _ _ _ _ _ _
       (WbRobRetained.prefix _ _ _ _ p L ltac:(lia)) C x ltac:(lia) z Z W) as U0.
     rewrite Flag in U0. exact U0.
   - exact (CsrPathIqSurvive.remains init env s k i u m n a b x L G Y ltac:(lia) (conj G0 T)). }
 destruct (CsrPathIqExit.path init env s a k b n L ltac:(lia) N T Run Hold)
  as [(j&J&h&E&Eq&F&B)|B].
 - exists j,h. split.
   + destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ j L (Nat.lt_le_incl _ _ (proj2 J)))) as [d H].
     split;[lia|exact (proj1 (proj2 (RobSpan.spec d _ H) h) E)].
   + split;[left;split;[lia|exact F]|rewrite Eq;exact B].
 - assert (W:branch env s k n a b) by exact (conj B T).
   pose proof (prior _ _ _ _ _ _ _ _ _ _ L W G Y) as X.
   pose proof (proj2 (entry_front _ _ _ _ _ L A)) as Z. cbv zeta in Z. rewrite Z in X.
   destruct k;[lia|]. pose proof (proj1 (RobCapacity.on_trace _ _ _ _ L)) as K.
   destruct (place _ _ K (current _ _ _ _ _ _ W)) as [R Q].
   exists (S k),(Z.to_nat (age (fst(s(S k))) n)). split.
   + destruct A. split;lia.
   + split;[right;split;lia|].
     change (RobPhysical.index (fst(s(S k))) (Z.to_nat (age (fst(s(S k))) n))) with
       (idx (fst(s(S k))) (Z.of_nat (Z.to_nat (age (fst(s(S k))) n)))).
     rewrite Z2Nat.id,Q by lia. exact W.
Qed.
Lemma retired_span init env s k i u m a b p n v z h :
 DutTrace.legal init env s (S k) -> StqFastTypeQPlain.no_atomic s (S k) ->
 Priority.event (env k) (env (S k)) (fst(s k)) i ->
 branch env s k (RobPhysical.index (fst(s k)) i) u m ->
 younger a b u m -> (a<p<=h /\ u<=h<=k)%nat -> branch env s h n a b ->
 StateNextProducer.mem_result (fst(s p)) n v z ->
 exists j l,(p<j<=k)%nat /\ Priority.event (env j) (env(S j)) (fst(s j)) l /\
 (flag (fst(s j)) 89879=false \/ (S l<RobSpan.count (fst(s j)))%nat) /\
 n=RobPhysical.index (fst(s j)) l /\ RobHistory.continuous env s a j n.
Proof.
 intros L N E G Y P A M.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct (Frame.at_edge _ _ _ _ K) as [d H].
 pose proof (proj1 (proj2 (RobSpan.spec _ _ H) i) (proj2 (proj2 E))) as I.
 pose proof (proj1 (proj1 G)) as Tx. assert (R:retired s k i) by (split;lia).
 destruct (prior_retirement init env s k i a b u m h n K (arrived _ _ _ R) G Y ltac:(lia) A)
  as (j&l&[J T]&W&C).
 assert (Idx:n=RobPhysical.index (fst(s j)) l).
 { apply Nat2Z.inj. rewrite <-(proj2 (proj2 A)),(proj2 (proj2 C)). reflexivity. }
 pose proof (proj1 (proj1 C)) as Aj.
 assert (Jk:(j<=k)%nat) by lia.
 assert (Pow:forall x,(a<=x<=S k)%nat -> DutTrace.signal (env x) reset_n_id 1 1).
 { intros x X. destruct (Nat.eq_dec x (S k)) as [->|D];[exact (proj1 E)|].
   destruct (Nat.eq_dec x k) as [->|D1];[exact (proj1 (proj2 E))|].
   destruct (Nat.lt_ge_cases x h);[exact (proj1 (proj1 (proj2 (proj1 A)) x ltac:(lia)))|].
   exact (proj1 (proj1 (proj2 (proj1 G)) x ltac:(lia))). }
 pose proof (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia)) as Lj.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ Lj)) as [e HJ].
 assert (Ev:Priority.event (env j) (env (S j)) (fst(s j)) l).
 { split;[apply Pow;lia|]. split;[apply Pow;lia|exact (proj2 (proj2 (RobSpan.spec _ _ HJ) l) T)]. }
 assert (Ok:flag (fst(s j)) 89879=false \/ (S l<RobSpan.count (fst(s j)))%nat).
 { destruct W as [[_ W]|[-> W]];[now left|right;lia]. }
 destruct (RobPhysical.event _ _ _ _ _ Lj Ev) as [_ [_ [[_ [Bound _]] Phys]]].
 assert (Before:(p<j)%nat).
 { destruct (Nat.lt_ge_cases p j);[assumption|].
   destruct (Nat.eq_dec p j) as [Eq|D].
   - subst p. pose proof (CsrPathIqLoadResult.active _ _ _ _ j _ _ _ L N ltac:(lia) M) as [_ [_ NZ]].
     exfalso. apply NZ. rewrite Idx. exact (proj2 (proj2 (Phys l (Nat.le_refl l))) (proj1 (CsrPathIqFault.clean _ _ HJ l T Ok))).
   - pose proof (PipelineResident.held _ _ _ _ _ _
       (WbRobRetained.prefix _ _ _ _ h L ltac:(lia)) (proj1 A) j ltac:(lia) (Z.of_nat l) ltac:(lia)
       ltac:(rewrite Idx;exact (eq_sym (RobProgress.index _ _)))) as X.
     destruct (flag (fst(s j)) 57664) eqn:F.
     + pose proof (RobRecover.suspended _ _ HJ F) as U. unfold RobOccupancy.used in U. lia.
     + unfold RobOccupancy.used in X. lia. }
 exists j,l. split;[lia|]. split;[exact Ev|]. split;[exact Ok|]. split;[exact Idx|]. rewrite Idx. exact (proj1 C).
Qed.
Lemma retired_after init env s k i u m a b p n v z :
 DutTrace.legal init env s (S k) -> StqFastTypeQPlain.no_atomic s (S k) ->
 Priority.event (env k) (env (S k)) (fst(s k)) i ->
 branch env s k (RobPhysical.index (fst(s k)) i) u m ->
 younger a b u m -> (u<=p<k)%nat -> branch env s p n a b ->
 StateNextProducer.mem_result (fst(s p)) n v z ->
 exists j l,(p<j<=k)%nat /\ Priority.event (env j) (env(S j)) (fst(s j)) l /\
 (flag (fst(s j)) 89879=false \/ (S l<RobSpan.count (fst(s j)))%nat) /\
 n=RobPhysical.index (fst(s j)) l /\ RobHistory.continuous env s a j n.
Proof.
 intros L N E G Y P A M. pose proof (proj1 (proj1 A)) as B.
 exact (retired_span init env s k i u m a b p n v z p L N E G Y ltac:(lia) A M).
Qed.
End NpcDeepLdIqLsuAge.
