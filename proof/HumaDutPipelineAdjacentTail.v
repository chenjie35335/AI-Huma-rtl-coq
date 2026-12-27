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
Module PipelineAdjacentTail.
Import StqFastTypeQRing StqFastTypeQRAge StqFastTypeQBBirth RobEnqueue RobCapacity NpcDeepTagOrder
 StqFastTypeQBNoKill StqFastTypeQBOrder.
Lemma last init env s q r a b :
 DutTrace.legal init env s q -> branch env s q r a b -> safe env s a q ->
 age (fst(s q)) r+1=Done.count (fst(s q)) ->
 forall x k,(x<q)%nat -> younger a b x k -> ~active (fst(s x)) k.
Proof.
 induction q as [|q IH];intros L [C G] S0 V x k I D A;[lia|].
 pose proof (proj1 C) as E.
 destruct (proj1 (proj2 C) q ltac:(lia)) as (K&F&R).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (advance _ _ _ _ _ L K F R) as [[[M [Y [U _]]] _] [X _]].
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (RobOccupancy.on_trace _ _ _ _ true L K) as J.
 rewrite (proj1 (RobCapacity.step d _ H Y)) in J.
 unfold next_count in J. rewrite F,(RobOccupancy.ordinary d _ H (proj2 (proj2 (S0 q ltac:(lia))))) in J.
 destruct (Nat.eq_dec a q) as [B|B].
 - subst a. rewrite (fresh _ _ _ _ H Y U G) in X.
   unfold younger in D. assert (x=q) by lia. subst x.
   pose proof (RobEnqueue.ordered _ _ _ (ltac:(lia):(b<k)%nat) (proj2 (proj1 G))) as W.
   pose proof (proj1 (position _ _ H _ A)) as T. unfold rank in *. lia.
 - destruct q;[lia|].
   pose proof (proj2 (proj2 (proj1 (proj2 C) q ltac:(lia)))) as R0.
   pose proof (proj1 (place _ _ Y R0)) as W.
   pose proof (proj1 (proj1 (proj2 (proj2 U)))) as Pos.
   destruct (Nat.eq_dec x (S q)) as [B0|B0].
   + subst x. pose proof (proj1 (position _ _ H _ A)). lia.
   + exact (IH P (conj (previous _ _ _ _ _ C ltac:(lia)) G)
       ltac:(intros p W0;apply S0;lia) ltac:(lia) x k ltac:(lia) D A).
Qed.
Theorem none init env s q r a b t m :
 DutTrace.legal init env s q -> branch env s q r a b -> (t<q)%nat ->
 safe env s a t -> PipelineAdjacentRob.relation s r a b t m ->
 forall x k, younger a b x k -> younger x k t m -> ~active (fst(s x)) k.
Proof.
 intros L [C G] T S0 [[E [B R]]|[E [B R]]] x k X Y A.
 - subst t. unfold younger in *. assert (x=a) by lia. subst x.
   pose proof (RobEnqueue.ordered _ _ _ (ltac:(lia):(b<k)%nat) (proj2 (proj1 G))) as W.
   pose proof (RobEnqueue.ordered _ _ _ (ltac:(lia):(k<m)%nat) (proj2 A)) as J.
   unfold rank in *. lia.
 - destruct (Nat.eq_dec x t) as [U|U].
   + subst x. unfold younger in Y.
     pose proof (RobEnqueue.ordered _ _ _ (ltac:(lia):(k<m)%nat) (proj2 A)).
     pose proof (RobTally.range (RobTally.take (fst(s t))) k). unfold rank in B. lia.
   + exact (last _ _ _ _ _ _ _ (MatchPath.earlier _ _ _ _ t L ltac:(lia))
      (conj (CsrPathIqOrdered.truncate env s a t q r ltac:(lia) C) G) S0 R x k
      ltac:(unfold younger in Y;lia) X A).
Qed.
End PipelineAdjacentTail.
