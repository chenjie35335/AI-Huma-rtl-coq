From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From Huma Require Import HumaDutFrame HumaDutRobDonePhysical.
From coqutil.Z Require Import BitOps.
Import Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutWbRob HumaDutWbRobRetained HumaDutWbRobNonzero
 HumaDutWbRobTransition HumaDutGprLast HumaDutWbRobPacket HumaDutPrf.
From Huma Require Import HumaDutArbResults HumaDutPipelineJoint HumaDutGprOpIq HumaDutGprLastPath.
From Huma Require Import HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutStqFastTypeQBHeldWaiting HumaDutStqFastTypeQBHeldRespond
 HumaDutStqFastTypeQBHeldOnceWindow HumaDutPipelineDispatch HumaDutStqFastTypeQBHeldOnceSlot.
From Huma Require Import HumaDutPipelineCoverage.
Module PipelinePending.
Import WbRob WbRobRetained WbRobNonzero WbRobTransition GprOpIq.
Theorem combined init env s k :
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k ->
 PipelineJoint.local s k /\ StqFastTypeQBHeldWaiting.covers env s k.
Proof. exact (PipelineCoverage.combined init env s k). Qed.
Definition pending env s k a t := StqFastTypeQBHeldWaiting.pending env s k a t.
Lemma store init env s k a t :
 DutTrace.legal init env s t -> StqFastTypeQPlain.no_atomic s t -> a<>0 ->
 pending env s k a t -> StqFastTypeQBHeldOnceWindow.source env s k a t.
Proof.
 intros L N Z G. exact (StqFastTypeQBHeldRespond.reduce _ _ _ _ _ _ L Z
   (StqFastTypeQBHeldWaiting.reduce _ _ _ _ _ _ L (proj2 (combined _ _ _ _ L N)) G)).
Qed.
Definition supplied (s:nat->IFF) k i :=
 let n:=RobPhysical.index (fst(s k)) i in let a:=Prf.preg (fst(s k)) i in
 forall t m, allocated_lane s k n t m ->
 forall p, (S(S t)<=p<k)%nat -> clears s p n ->
 (forall w l r, In (w,(l,r)) mapping -> enabled (fst(s p)) w=true ->
     rob_idx (fst(s p)) w=Z.of_nat n -> issue (PipelineDispatch.request n) s k p t m w r) /\
 forall j, (p<=j)%nat -> GprLast.last s a k j ->
   GprLastPath.lsu (fst(s j)) a /\
   forall w l r, In (w,(l,r)) mapping -> ArbResults.hit (fst(s j)) a l r=true ->
      rob_idx (fst(s j)) w=Z.of_nat n.
Theorem reduce init env s k i :
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k ->
 supplied s k i -> PipelineDispatch.supplied s k i.
Proof.
 intros L B D. destruct (combined _ _ _ _ L B) as [A G].
 split;[exact A|]. intros t m Alloc p P Clear.
 destruct (D _ _ Alloc _ P Clear) as [U Y]. split;[exact U|].
 intros j J H. destruct (Y j J H) as [F R]. split;[exact F|].
 intros w l r M X. pose proof (R w l r M X) as Z. split;[exact Z|].
 intros _. left. pose proof (proj1 H) as T.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ j L ltac:(lia))) as [d Obs].
 rewrite (WbRobPacket.route _ _ _ _ _ _ Obs M) in X.
 pose proof (proj1 (andb_true_iff _ _) X) as S0.
 pose (n:=RobPhysical.index (fst(s k)) i).
 assert (W:StqFastTypeQBHeldOnceSlot.port (fst(s j)) n w l r).
 { split;[exact M|]. split;[exact (proj1 S0)|]. rewrite Z,Nat2Z.id. reflexivity. }
 exact (proj2 (proj2 (proj2 (StqFastTypeQBHeldWaiting.result _ _ _ _ _ _ _ _ _ L G T W)))).
Qed.
End PipelinePending.
