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
From Huma Require Import HumaDutPipelineAdjacentRepair HumaDutWbRobRetained HumaDutMatchFront.
Module PipelineLastEmpty.
Import StqFastTypeQRing StqFastTypeQRAge StqFastTypeQBBirth RobEnqueue RobCapacity NpcDeepTagOrder
 StqFastTypeQBNoKill StqFastTypeQBOrder LoadLogic MatchDecodeBus.
Definition idle (env:nat->State) (s:nat->IFF) x j :=
 forall y,(x<y<j)%nat -> DutTrace.signal (env y) reset_n_id 1 1 /\
   flag (fst(s y)) 89879=false /\ RobOccupancy.used (fst(s y))=0.
Lemma first init env s q x n t m :
 DutTrace.legal init env s q -> branch env s q n t m ->
 flag (fst(s x)) 89879=true -> (x<q)%nat -> idle env s x q ->
 age (fst(s q)) n=0 ->
 (x<t)%nat /\ Done.count (fst(s t))=0 /\ RobEnqueue.rank (fst(s t)) m=0.
Proof.
 induction q as [|q IH];intros L [D T] F U W V;[lia|].
 pose proof (proj1 D) as B.
 destruct (proj1 (proj2 D) q ltac:(lia)) as (K&G&R).
 assert (X:(x<t)%nat).
 { destruct (Nat.lt_ge_cases x t);[assumption|].
   rewrite (proj1 (proj2 (proj1 (proj2 D) x ltac:(lia)))) in F. discriminate. }
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (advance _ _ _ _ _ L K G R) as [[[M [Y [Z _]]] _] [A _]].
 pose proof (proj2 (proj2 (W q ltac:(lia)))) as J.
 destruct (Nat.eq_dec t q) as [E|E].
 2:{ exact (IH P (conj (previous _ _ _ _ _ D ltac:(lia)) T) F ltac:(lia)
       ltac:(intros y I;apply W;lia) ltac:(lia)). }
 subst t. destruct (Frame.at_edge _ _ _ _ P) as [d H].
 rewrite (fresh _ _ _ _ H Y Z T) in A.
 pose proof (proj1 (position _ _ H _ (proj1 T))). unfold valid in Y. repeat split;lia.
Qed.
Lemma vacant init env s x q :
 DutTrace.legal init env s q -> idle env s x q -> Done.count (fst(s q))=0 ->
 safe env s (S x) q /\
 forall y,(x<y<q)%nat -> RobOccupancy.incoming (fst(s y))=0.
Proof.
 induction q as [|q IH];intros L W V;[split;intros y Hi;lia|].
 destruct (Nat.lt_ge_cases x q) as [B|B];[|split;intros y Hi;lia].
 destruct (W q ltac:(lia)) as (K&F&R).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (RobOccupancy.on_trace _ _ _ _ true L K) as J.
 assert (Y:valid (fst(s q))) by (destruct q;[lia|exact (proj1 (RobCapacity.on_trace _ _ _ _ P))]).
 rewrite (proj1 (RobCapacity.step d _ H Y)) in J. unfold next_count in J. rewrite F in J.
 destruct (flag (fst(s q)) 236994) eqn:Repair.
 - pose proof (proj1 (StqFastTypeQRRepair.repair d _ H Repair F)) as Z.
   rewrite Z,(RobRecover.kept _ _ H) in J. unfold RobRecover.offset in J.
   pose proof (Z.mod_pos_bound (RobRecover.redirect (fst(s q))-RobCursor.head (fst(s q))) 128 ltac:(lia)). lia.
 - rewrite (RobOccupancy.ordinary d _ H Repair) in J.
   pose proof (RobCapacity.safe d _ H Y) as Bound. unfold bounded in Bound.
   destruct (IH P ltac:(intros y T;apply W;lia) ltac:(lia)) as [A C].
   split;intros y T;destruct (Nat.eq_dec y q) as [->|E].
   + exact (conj (PipelineAdjacentRepair.normal _ K) (conj F Repair)).
   + apply A;lia.
   + lia.
   + apply C;lia.
Qed.
Import StqFastTypeQBOrigin MatchPipeEdge.
Local Notation pop:=NpcDeepJalIbAgePop.pop.
Lemma empty init env s t x m p:
 DutTrace.legal init env s t -> RobEnqueue.active (fst(s t)) m -> rename_time env s t=Some p ->
 (x<t)%nat -> flag (fst(s x)) 89879=true -> idle env s x t -> Done.count (fst(s t))=0 ->
 RobEnqueue.rank (fst(s t)) m=0 ->
 (x<p)%nat /\ (forall k,(x<k<p)%nat -> NpcDeepJalIbAgeLive.running env s k=true /\ pop (fst(s k))=0) /\ m=O.
Proof.
 intros L M P X F Idle Nil Z. destruct (vacant _ _ _ _ _ L Idle Nil) as [W N].
 pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ P) as U.
 pose proof (StqFastTypeQBSpan.dispatch_safe _ _ _ _ _ _ L ltac:(lia) M P) as V.
 assert (D:(x<p)%nat).
 { destruct (Nat.lt_ge_cases x p);[assumption|]. rewrite (proj1 (proj2 (V x ltac:(lia)))) in F. discriminate. }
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
   split. { destruct (W k ltac:(lia)) as [R0 S0]. unfold NpcDeepJalIbAgeLive.running,MatchFront.cycle. rewrite R0,(NpcDeepJalIbAgeLaunch.normal _ _ O0 S0). reflexivity. }
   apply (PipelineAdjacentLane.amount _ _ O O0 ltac:(lia)). intros i I. split;[|lia].
   intro Z0. exact (False_rect _ (Y k i ltac:(lia) I ltac:(left;lia) Z0)).
 - destruct (Nat.eq_dec m O);[assumption|].
   destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ p L ltac:(lia))) as [d O0].
   exfalso. exact (Y p O ltac:(lia) ltac:(lia) ltac:(unfold younger;lia)
    (PipelineAdjacentDecode.prefix _ _ m O O0 ltac:(pose proof (proj1 M);lia)
       (PipelineAdjacentLane.source _ _ _ _ _ _ L M P))).
Qed.
End PipelineLastEmpty.
