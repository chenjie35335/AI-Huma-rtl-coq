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
From Huma Require Import HumaDutEdge HumaDutRobDoneBase.

From Huma Require Import HumaDutWbRobEnqueue HumaDutRobDoneEnqueue HumaDutRobDoneHistory.

From Huma Require Import HumaDutWbRobEnqueue.

From Huma Require Import HumaDutRobDoneHistory HumaDutStqFastTypeQBBirth.

From Huma Require Import HumaDutStqFastTypeQBOrder HumaDutStqFastTypeQRAge HumaDutStqFastTypeQRing
 HumaDutRobDoneCapacity.

From Huma Require Import HumaDutNpcDeepTagOrder HumaDutWbRobGeneration HumaDutRobDonePhysical 
 HumaDutFrontRetired HumaDutStqFastTypeQNoA HumaDutSharedIssue HumaDutRobDoneSpan
 HumaDutContNextGate HumaDutCsrPathIqOrdered HumaDutRetire.
From Huma Require Import HumaDutPipelineAdjacentRob HumaDutStqFastTypeQBNoKill HumaDutRobDoneTally HumaDutRobDoneOccupancy HumaDutRobDoneRecovery HumaDutMatchPath.
From Huma Require Import HumaDutPipelineAdjacentDecode HumaDutPipelineAdjacentTail
 HumaDutStqFastTypeQBDispatchOrder HumaDutStqFastTypeQBSpan HumaDutStqFastTypeQBPipeLive
 HumaDutStqFastTypeQBOrigin HumaDutStqFastTypeQBTime HumaDutMatchPipeEdge
 HumaDutNpcDeepJalIbAgePop HumaDutStqFastTypeQBFire HumaDutMatchDecodeBus.
Module PipelineAdjacentLane.
Import StqFastTypeQBBirth StqFastTypeQBOrder StqFastTypeQBNoKill StqFastTypeQBOrigin MatchPipeEdge.
Lemma source init env s t m p :
 DutTrace.legal init env s t -> RobEnqueue.active (fst(s t)) m -> rename_time env s t=Some p ->
 accepted (fst(s p)) m.
Proof.
 intros L M P. pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ P).
 destruct (dispatch _ _ _ _ _ L ltac:(lia) M) as (x&X&_&_&V). rewrite P in X. inversion X. assumption.
Qed.
Lemma between init env s j r n a b t m h p :
 DutTrace.legal init env s j -> branch env s j r a b -> branch env s j n t m ->
 PipelineAdjacentRob.relation s r a b t m -> rename_time env s a=Some h -> rename_time env s t=Some p ->
 safe env s h t -> forall k i,(i<8)%nat -> younger h b k i -> younger k i p m -> ~accepted (fst(s k)) i.
Proof.
 intros L B T Rel H P W k i I X Y Z.
 pose proof (proj1 (proj1 T)) as T0. pose proof (proj1 (proj1 B)) as A0.
 pose proof (proj1 (proj2 T)) as M. pose proof (proj1 (proj2 B)) as V.
 pose proof (MatchPath.earlier _ _ _ _ t L ltac:(lia)) as J.
 pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ H) as E.
 assert (F:safe env s k t) by (intros x U;apply W;unfold younger in X;lia).
 destruct (StqFastTypeQBPipeLive.before _ _ _ _ _ _ _ _ J I Z F Y P M) as (x&U&R&A).
 pose proof (proj2 (StqFastTypeQBDispatchOrder.ordered init env s j a b x i h k L ltac:(lia) ltac:(lia) V A H R) X) as Q.
 pose proof (proj2 (StqFastTypeQBDispatchOrder.ordered init env s j x i t m k p L ltac:(lia) ltac:(lia) A M R P) Y) as D.
 exact (PipelineAdjacentTail.none init env s j r a b t m L B T0
   ltac:(intros y Y0;apply W;lia) Rel x i Q D A).
Qed.
Theorem same init env s j r n a b t m h :
 DutTrace.legal init env s j -> branch env s j r a b -> branch env s j n t m ->
 PipelineAdjacentRob.relation s r a b t m -> rename_time env s a=Some h -> rename_time env s t=Some h ->
 m=S b.
Proof.
 intros L B T Rel H P.
 pose proof (proj1 (proj1 T)) as T0. pose proof (proj1 (proj1 B)) as A0.
 pose proof (proj1 (proj2 T)) as M. pose proof (proj1 (proj2 B)) as V.
 pose proof (MatchPath.earlier _ _ _ _ t L ltac:(lia)) as J.
 pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ P) as E.
 pose proof (StqFastTypeQBSpan.dispatch_safe _ _ _ _ _ _ J ltac:(lia) M P) as W.
 assert (Y:younger a b t m) by (unfold younger;destruct Rel as [[? [? _]]|[? _]];lia).
 pose proof (proj1 (StqFastTypeQBDispatchOrder.ordered init env s j a b t m h h L ltac:(lia) ltac:(lia) V M H P) Y) as G.
 unfold younger in G. destruct (Nat.eq_dec m (S b));[assumption|].
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ h J ltac:(lia))) as [d O].
 pose proof (proj1 M) as U.
 exact (False_rect _ (between _ _ _ _ _ _ _ _ _ _ _ _ L B T Rel H P W h (S b) ltac:(lia)
  ltac:(unfold younger;lia) ltac:(unfold younger;lia) (PipelineAdjacentDecode.prefix _ _ m (S b) O ltac:(lia) (source _ _ _ _ _ _ J M P)))).
Qed.
Theorem grouped init env s j r n a b m :
 DutTrace.legal init env s j -> branch env s j r a b -> branch env s j n a m ->
 PipelineAdjacentRob.relation s r a b a m -> (0<a)%nat -> m=S b.
Proof.
 intros L B T Rel A.
 destruct (dispatch _ _ _ _ _ (MatchPath.earlier _ _ _ _ a L (Nat.lt_le_incl _ _ (proj1 (proj1 T)))) A
   (proj1 (proj2 T))) as (h&H&_).
 exact (same _ _ _ _ _ _ _ _ _ _ _ L B T Rel H H).
Qed.
Local Notation pop:=NpcDeepJalIbAgePop.pop.
Local Notation taken:=NpcDeepJalIbAgePop.accepted.
Lemma take d st i: observed d st -> (i<8)%nat -> (taken st i=true <-> accepted st i).
Proof.
 intros H I.
 assert (A:forall k,NpcDeepJalIbAgePop.consume st k=true <-> accepted st k).
 { intro k. unfold NpcDeepJalIbAgePop.consume,StqFastTypeQBFire.fire,accepted.
   rewrite !andb_true_iff,!negb_true_iff. tauto. }
 induction i as [|i IH];[exact (A O)|].
 change (taken st i && NpcDeepJalIbAgePop.consume st (S i)=true <-> accepted st (S i)).
 rewrite andb_true_iff,(IH ltac:(lia)),A.
 split;[tauto|intro Q]. exact (conj (PipelineAdjacentDecode.prefix _ _ (S i) i H ltac:(lia) Q) Q).
Qed.
Lemma amount d st c : observed d st -> (c<=8)%nat ->
 (forall k,(k<8)%nat -> (accepted st k <-> (k<c)%nat)) -> pop st=Z.of_nat c.
Proof.
 intros H C A. unfold NpcDeepJalIbAgePop.pop.
 assert (Y:forall n,(n<=8)%nat -> RobTally.tally (taken st) n=Z.of_nat (Nat.min n c)).
 { induction n as [|n IH];intro I;[reflexivity|].
   cbn [RobTally.tally]. rewrite IH by lia.
   pose proof (take _ _ n H ltac:(lia)) as E. rewrite A in E by lia.
   destruct (taken st n);cbn [Z.b2z];[lia|assert ((c<=n)%nat) by (destruct (Nat.lt_ge_cases n c) as [l|l];[discriminate (proj2 E l)|lia]);lia]. }
 rewrite Y by lia. f_equal. lia.
Qed.
Theorem cross init env s j r n a b t m h p :
 DutTrace.legal init env s j -> branch env s j r a b -> branch env s j n t m ->
 PipelineAdjacentRob.relation s r a b t m -> rename_time env s a=Some h -> rename_time env s t=Some p ->
 (h<p)%nat -> safe env s h t ->
 pop (fst(s h))=Z.of_nat b+1 /\ (forall k,(h<k<p)%nat -> pop (fst(s k))=0) /\ m=O.
Proof.
 intros L B T Rel H P D W.
 pose proof (proj1 (proj1 T)) as T0. pose proof (proj1 (proj1 B)) as A0.
 pose proof (proj1 (proj2 T)) as M. pose proof (proj1 (proj2 B)) as V.
 pose proof (proj1 M) as U. pose proof (proj1 V) as R.
 pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ P) as E.
 pose proof (between _ _ _ _ _ _ _ _ _ _ _ _ L B T Rel H P W) as X.
 split;[|split].
 - destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ h L ltac:(lia))) as [d O0].
   replace (Z.of_nat b+1) with (Z.of_nat (S b)) by lia. apply (amount _ _ (S b) O0 ltac:(lia)).
   intros k K. split.
   + intro Z. destruct (Nat.lt_ge_cases k (S b));[assumption|].
     exfalso. exact (X h k K ltac:(unfold younger;lia) ltac:(unfold younger;lia) Z).
   + intro Y. exact (PipelineAdjacentDecode.prefix _ _ b k O0 ltac:(lia)
      (source _ _ _ _ _ _ (MatchPath.earlier _ _ _ _ a L ltac:(lia)) V H)).
 - intros k Q. destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ k L ltac:(lia))) as [d O0].
   apply (amount _ _ O O0 ltac:(lia)). intros i I. split;[|lia].
   intro Z. exfalso. exact (X k i I ltac:(unfold younger;lia) ltac:(unfold younger;lia) Z).
 - destruct (Nat.eq_dec m O);[assumption|].
   destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ p L ltac:(lia))) as [d O0].
   exfalso. exact (X p O ltac:(lia) ltac:(unfold younger;lia) ltac:(unfold younger;lia)
    (PipelineAdjacentDecode.prefix _ _ m O O0 ltac:(lia)
       (source _ _ _ _ _ _ (MatchPath.earlier _ _ _ _ t L ltac:(lia)) M P))).
Qed.
End PipelineAdjacentLane.
