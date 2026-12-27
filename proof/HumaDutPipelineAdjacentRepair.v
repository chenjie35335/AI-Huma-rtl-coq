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
Module PipelineAdjacentRepair.
Import StqFastTypeQRing StqFastTypeQRAge StqFastTypeQBBirth RobEnqueue RobCapacity NpcDeepTagOrder
 StqFastTypeQBNoKill StqFastTypeQBOrder LoadLogic MatchDecodeBus.
Definition recovered env (s:nat->IFF) r a t x :=
 (a<x<t)%nat /\ flag (fst(s x)) 236994=true /\ slot (fst(s x))=r /\
 safe env s (S x) t /\ forall y,(x<y<t)%nat -> RobOccupancy.incoming (fst(s y))=0.
Lemma normal en: DutTrace.signal en reset_n_id 1 1 -> powered en=true.
Proof. intros [_ H]. unfold powered,flag,Bus.word. unfold reset_n_id in H. rewrite H. reflexivity. Qed.
Lemma tail init env s q r a b :
 DutTrace.legal init env s q -> (0<a)%nat -> branch env s q r a b ->
 age (fst(s q)) r+1=Done.count (fst(s q)) ->
 safe env s a q \/ exists x,recovered env s r a q x.
Proof.
 induction q as [|q IH];intros L Pos [C G] V;[destruct C;lia|].
 pose proof (proj1 C) as E.
 destruct (proj1 (proj2 C) q ltac:(lia)) as (K&F&R).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (advance _ _ _ _ _ L K F R) as [[[M [Y [U _]]] _] [X _]].
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (RobOccupancy.on_trace _ _ _ _ true L K) as J.
 rewrite (proj1 (RobCapacity.step d _ H Y)) in J.
 unfold next_count in J. rewrite F in J.
 destruct (flag (fst(s q)) 236994) eqn:Repair.
 - pose proof (proj1 (StqFastTypeQRRepair.repair d _ H Repair F)) as Z.
   rewrite Z,(RobRecover.kept _ _ H) in J.
   rewrite (RobRecover.suspended _ _ H Z) in X.
   assert (A:(a<q)%nat).
   { destruct (Nat.eq_dec a q) as [B|B];[|lia]. subst a.
     pose proof (proj1 (position _ _ H _ (proj1 G))) as Q. rewrite (RobRoom.recovered _ _ H Z) in Q. lia. }
   right. exists q. split;[lia|]. split;[exact Repair|]. split;[|split;intros y W;lia].
   assert (R0:RobRecover.resident (fst(s q)) r).
   { destruct q;[lia|]. exact (proj2 (proj2 (proj1 (proj2 C) q ltac:(lia)))). }
   pose proof (proj2 (place _ _ Y R0)) as W.
   replace (age (fst(s q)) r) with (RobRecover.offset (fst(s q))) in W by lia.
   unfold idx,RobProgress.address,RobRecover.offset in W. rewrite Z.add_mod_idemp_r in W by lia.
   replace (RobCursor.head (fst(s q))+(RobRecover.redirect (fst(s q))-RobCursor.head (fst(s q))))
     with (RobRecover.redirect (fst(s q))) in W by lia.
   destruct (PhysicalPc.get d _ H 236996 7 849 1024 ltac:(vm_compute;auto)) as [D _].
   change (0<=RobRecover.redirect (fst(s q))<128) in D. rewrite Z.mod_small in W by lia. exact W.
 - rewrite (RobOccupancy.ordinary d _ H Repair) in J.
   assert (At:powered (env q)=true /\ steady (fst(s q))) by (exact (conj (normal _ K) (conj F Repair))).
   destruct (Nat.eq_dec a q) as [B|B].
   + left. intros y T. replace y with q by lia. exact At.
   + assert (R0:RobRecover.resident (fst(s q)) r).
     { destruct q;[lia|]. exact (proj2 (proj2 (proj1 (proj2 C) q ltac:(lia)))). }
     pose proof (proj1 (place _ _ Y R0)) as W. pose proof (proj1 (proj1 (proj2 (proj2 U)))) as I.
     destruct (IH P Pos (conj (previous _ _ _ _ _ C ltac:(lia)) G) ltac:(lia)) as [S0|(x&T&Q&Z&S0&N)].
     * left. intros y T. destruct (Nat.eq_dec y q) as [->|D];[exact At|apply S0;lia].
     * right. exists x. split;[lia|]. refine (conj Q (conj Z (conj _ _))).
       -- intros y B0. destruct (Nat.eq_dec y q) as [->|D];[exact At|apply S0;lia].
       -- intros y B0. destruct (Nat.eq_dec y q) as [->|D];[lia|apply N;lia].
Qed.
Import StqFastTypeQBOrigin MatchPipeEdge.
Local Notation pop:=NpcDeepJalIbAgePop.pop.
Lemma empty init env s t x r a m p:
 DutTrace.legal init env s t -> RobEnqueue.active (fst(s t)) m -> rename_time env s t=Some p ->
 recovered env s r a t x -> RobEnqueue.rank (fst(s t)) m=0 ->
 (x<p)%nat /\ (forall k,(x<k<p)%nat -> pop (fst(s k))=0) /\ m=O.
Proof.
 intros L M P (X&F&Q&W&N) Z.
 pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ P) as U.
 pose proof (StqFastTypeQBSpan.dispatch_safe _ _ _ _ _ _ L ltac:(lia) M P) as V.
 assert (D:(x<p)%nat).
 { destruct (Nat.lt_ge_cases x p);[assumption|]. rewrite (proj2 (proj2 (V x ltac:(lia)))) in F. discriminate. }
 assert (Y:forall k i,(x<k)%nat -> (i<8)%nat -> younger k i p m -> ~accepted (fst(s k)) i).
 { intros k i K I B A.
   destruct (StqFastTypeQBPipeLive.before _ _ _ _ _ _ _ _ L I A
     ltac:(intros v T;apply W;lia) B P M) as (y&T&R&G).
   pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ R) as J.
   destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ y L T)) as [d O0].
   destruct (Nat.eq_dec y t) as [E|E].
   - subst y. rewrite P in R. inversion R;subst k. unfold younger in B.
     pose proof (RobEnqueue.ordered _ _ _ (ltac:(lia):(i<m)%nat) (proj2 G)).
     pose proof (RobTally.range (RobTally.take (fst(s t))) i). unfold rank in Z. lia.
   - pose proof (proj1 (RobEnqueue.position _ _ O0 _ G)) as Z0. rewrite (N y ltac:(lia)) in Z0. lia. }
 split;[exact D|]. split.
 - intros k T. destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ k L ltac:(lia))) as [d O0].
   apply (PipelineAdjacentLane.amount _ _ O O0 ltac:(lia)). intros i I. split;[|lia].
   intro Z0. exact (False_rect _ (Y k i ltac:(lia) I ltac:(left;lia) Z0)).
 - destruct (Nat.eq_dec m O);[assumption|].
   destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ p L ltac:(lia))) as [d O0].
   exfalso. exact (Y p O ltac:(lia) ltac:(lia) ltac:(unfold younger;lia)
    (PipelineAdjacentDecode.prefix _ _ m O O0 ltac:(pose proof (proj1 M);lia)
       (PipelineAdjacentLane.source _ _ _ _ _ _ L M P))).
Qed.
Theorem split_path init env s j r n a b t m h p :
 DutTrace.legal init env s j -> branch env s j r a b -> branch env s j n t m ->
 PipelineAdjacentRob.relation s r a b t m -> rename_time env s a=Some h -> rename_time env s t=Some p ->
 safe env s h t \/ exists x,(a<x<p)%nat /\ NpcDeepJalIbAgeNext.clear (fst(s x))=true /\
   slot (fst(s x))=r /\ (forall k,(x<k<p)%nat -> NpcDeepJalIbAgeLive.running env s k=true /\ pop (fst(s k))=0) /\ m=O.
Proof.
 intros L B T Rel H P. pose proof (proj1 (proj1 T)) as U.
 pose proof (MatchPath.earlier _ _ _ _ t L ltac:(lia)) as K.
 pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ H) as E.
 pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ P) as D.
 pose proof (StqFastTypeQBSpan.dispatch_safe _ _ _ _ _ _ (MatchPath.earlier _ _ _ _ a L
   (Nat.lt_le_incl _ _ (proj1 (proj1 B)))) ltac:(lia) (proj1 (proj2 B)) H) as W.
 destruct Rel as [[-> _]|[A [Z R]]];[now left|].
 destruct (tail init env s t r a b K ltac:(lia)
    (conj (CsrPathIqOrdered.truncate env s a t j r ltac:(lia) (proj1 B)) (proj2 B)) R) as [V|(x&G)].
 - left. intros y Y. destruct (Nat.lt_ge_cases y a);[apply W|apply V];lia.
 - right. pose proof (empty _ _ _ _ _ _ _ _ _ K (proj1 (proj2 T)) P G Z) as (X&Y&M).
   destruct G as (G&F&Q&V&_). exists x. split;[lia|]. split.
   + destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ x K ltac:(lia))) as [d O0].
     destruct (NpcDeepJalIbAgeNext.clear _) eqn:C;[reflexivity|].
     rewrite (proj2 (NpcDeepJalIbAgeTail.normal _ _ O0 C)) in F. discriminate.
   + refine (conj Q (conj _ M)). intros k I. split;[|exact (Y k I)].
     destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ k K ltac:(lia))) as [d O0].
     destruct (V k ltac:(lia)) as [R0 S0].
     unfold NpcDeepJalIbAgeLive.running. change (powered (env k) && negb (NpcDeepJalIbAgeNext.clear (fst(s k)))=true).
     rewrite R0,(NpcDeepJalIbAgeLaunch.normal _ _ O0 S0). reflexivity.
Qed.
End PipelineAdjacentRepair.
