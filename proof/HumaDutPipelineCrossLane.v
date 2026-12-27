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
From Huma Require Import HumaDutPipelineAdjacentLane HumaDutStqFastTypeQRRepair HumaDutRobDoneRoom HumaDutLoadCore HumaDutBus HumaDutPc HumaDutRobDoneProgress HumaDutRobDoneCursor.
From Huma Require Import HumaDutNpcDeepJalIbAgeNext HumaDutNpcDeepJalIbAgeLive HumaDutNpcDeepJalIbAgeTail HumaDutNpcDeepJalIbAgeLaunch.

From Huma Require Import HumaDutWbRobRetained HumaDutPipelineLastIdle HumaDutPipelineCrossRob
 HumaDutPipelineAdjacentRepair HumaDutContLast.

From Huma Require Import HumaDutPipelineCrossCut.
Module PipelineCrossLane.
Import StqFastTypeQBBirth StqFastTypeQBOrder StqFastTypeQBNoKill StqFastTypeQBOrigin MatchPipeEdge PipelineAdjacentLane.
Lemma ordered env s q r a b t m:
 PipelineCrossCut.relation env s q r a b t m -> younger a b t m.
Proof. unfold younger. intros [[B [C _]]|[_ [k [T _]]]];lia. Qed.
Lemma none init env s j q r a b t m:
 DutTrace.legal init env s j -> (q<=j)%nat -> branch env s q r a b -> (t<j)%nat ->
 safe env s a t -> PipelineCrossCut.relation env s q r a b t m ->
 forall x k, younger a b x k -> younger x k t m -> ~RobEnqueue.active (fst(s x)) k.
Proof.
 intros L Q B T W [[J [E R]]|[Z (c&U&V&Y&K)]] x k X D A.
 - subst t. unfold younger in *. assert (x=a) by lia. subst x.
   destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ a L ltac:(lia))) as [d H].
   pose proof (RobEnqueue.ordered _ _ _ (ltac:(lia):(b<k)%nat) (proj2 (proj1 (proj2 B)))) as P.
   pose proof (RobEnqueue.ordered _ _ _ (ltac:(lia):(k<m)%nat) (proj2 A)) as P'.
   unfold RobEnqueue.rank in *. lia.
 - destruct (Nat.lt_ge_cases x c) as [I|I].
   + exact (PipelineAdjacentTail.last init env s c r a b
       (MatchPath.earlier _ _ _ _ c L ltac:(lia))
       (conj (CsrPathIqOrdered.truncate env s a c q r ltac:(lia) (proj1 B)) (proj2 B))
       ltac:(intros y M;apply W;lia) Y x k I X A).
   + unfold younger in D. destruct (Nat.eq_dec x t) as [->|J].
     * pose proof (RobEnqueue.ordered _ _ _ (ltac:(lia):(k<m)%nat) (proj2 A)).
       pose proof (RobTally.range (RobTally.take (fst(s t))) k). unfold RobEnqueue.rank in Z. lia.
     * destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ x L ltac:(lia))) as [d H].
       pose proof (proj1 (RobEnqueue.position _ _ H _ A)).
       pose proof (proj2 K x ltac:(lia)). lia.
Qed.
Lemma between init env s j q r n a b t m h p :
 DutTrace.legal init env s j -> (q<=j)%nat -> branch env s q r a b -> branch env s j n t m ->
 PipelineCrossCut.relation env s q r a b t m -> rename_time env s a=Some h -> rename_time env s t=Some p ->
 safe env s h t -> forall k i,(i<8)%nat -> younger h b k i -> younger k i p m -> ~accepted (fst(s k)) i.
Proof.
 intros L Q0 B T Rel H P W k i I X Y Z.
 pose proof (proj1 (proj1 T)) as T0. pose proof (proj1 (proj1 B)) as A0.
 pose proof (proj1 (proj2 T)) as M. pose proof (proj1 (proj2 B)) as V.
 pose proof (MatchPath.earlier _ _ _ _ t L ltac:(lia)) as J.
 pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ H) as E.
 assert (F:safe env s k t) by (intros x U;apply W;unfold younger in X;lia).
 destruct (StqFastTypeQBPipeLive.before _ _ _ _ _ _ _ _ J I Z F Y P M) as (x&U&R&A).
 pose proof (proj2 (StqFastTypeQBDispatchOrder.ordered init env s j a b x i h k L ltac:(lia) ltac:(lia) V A H R) X) as Q.
 pose proof (proj2 (StqFastTypeQBDispatchOrder.ordered init env s j x i t m k p L ltac:(lia) ltac:(lia) A M R P) Y) as D.
 exact (none init env s j q r a b t m L Q0 B T0
   ltac:(intros y Y0;apply W;lia) Rel x i Q D A).
Qed.
Theorem same init env s j q r n a b t m h :
 DutTrace.legal init env s j -> (q<=j)%nat -> branch env s q r a b -> branch env s j n t m ->
 PipelineCrossCut.relation env s q r a b t m -> rename_time env s a=Some h -> rename_time env s t=Some h ->
 m=S b.
Proof.
 intros L Q0 B T Rel H P.
 pose proof (proj1 (proj1 T)) as T0. pose proof (proj1 (proj1 B)) as A0.
 pose proof (proj1 (proj2 T)) as M. pose proof (proj1 (proj2 B)) as V.
 pose proof (MatchPath.earlier _ _ _ _ t L ltac:(lia)) as J.
 pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ P) as E.
 pose proof (StqFastTypeQBSpan.dispatch_safe _ _ _ _ _ _ J ltac:(lia) M P) as W.
 assert (Y:younger a b t m) by exact (ordered _ _ _ _ _ _ _ _ Rel).
 pose proof (proj1 (StqFastTypeQBDispatchOrder.ordered init env s j a b t m h h L ltac:(lia) ltac:(lia) V M H P) Y) as G.
 unfold younger in G. destruct (Nat.eq_dec m (S b));[assumption|].
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ h J ltac:(lia))) as [d O].
 pose proof (proj1 M) as U.
 exact (False_rect _ (between _ _ _ _ _ _ _ _ _ _ _ _ _ L Q0 B T Rel H P W h (S b) ltac:(lia)
  ltac:(unfold younger;lia) ltac:(unfold younger;lia) (PipelineAdjacentDecode.prefix _ _ m (S b) O ltac:(lia) (source _ _ _ _ _ _ J M P)))).
Qed.
Theorem cross init env s j q r n a b t m h p :
 DutTrace.legal init env s j -> (q<=j)%nat -> branch env s q r a b -> branch env s j n t m ->
 PipelineCrossCut.relation env s q r a b t m -> rename_time env s a=Some h -> rename_time env s t=Some p ->
 (h<p)%nat -> safe env s h t ->
 NpcDeepJalIbAgePop.pop (fst(s h))=Z.of_nat b+1 /\ (forall k,(h<k<p)%nat -> NpcDeepJalIbAgePop.pop (fst(s k))=0) /\ m=O.
Proof.
 intros L Q0 B T Rel H P D W.
 pose proof (proj1 (proj1 T)) as T0. pose proof (proj1 (proj1 B)) as A0.
 pose proof (proj1 (proj2 T)) as M. pose proof (proj1 (proj2 B)) as V.
 pose proof (proj1 M) as U. pose proof (proj1 V) as R.
 pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ P) as E.
 pose proof (between _ _ _ _ _ _ _ _ _ _ _ _ _ L Q0 B T Rel H P W) as X.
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
End PipelineCrossLane.

