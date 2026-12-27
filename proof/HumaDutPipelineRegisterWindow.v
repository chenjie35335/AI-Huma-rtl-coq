From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From Huma Require Import HumaDutPriority HumaDutRobDonePhysical.
From coqutil.Z Require Import BitOps.

#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutWbRob HumaDutWbRobNonzero.
From Huma Require Import HumaDutStqFastTypeQBHeldRelay HumaDutStqFastTypeQBHeldSelectAlu
 HumaDutGprIqLayout.

From Huma Require Import HumaDutGprIqGrant.

From Huma Require Import HumaDutRobDonePhysical.
From Huma Require Import HumaDutWbRobTransition.
From Huma Require Import HumaDutPipelineRegisterGrant.
From Huma Require Import HumaDutPipelineSourceValue.
Module PipelineRegisterWindow.
Import WbRob WbRobNonzero WbRobTransition StqFastTypeQBHeldSelectAlu.
Definition inputs (s:nat->IFF) k i x :=
 let n:=RobPhysical.index (fst(s k)) i in
 forall t m,allocated_lane s k n t m ->
 forall p,(S(S t)<=p<k)%nat -> clears s p n ->
 forall u,(u<6)%nat -> enabled (fst(s p)) (win u)=true -> rob_idx (fst(s p)) (win u)=Z.of_nat n ->
 forall q, StqFastTypeQBHeldRelay.prior s p n u q ->
 GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 forall b, PipelineSourceValue.ready s k i q x b.
Theorem reduce init env s k i x :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 inputs s k i x -> PipelineRegisterGrant.available s k i x.
Proof.
 intros L E D t m A p P Cl u U En Y q Q G b.
 refine (PipelineSourceValue.read init env s k i t m q x b L E A _ (D t m A p P Cl u U En Y q Q G b)).
 pose proof (proj1 Q). destruct G as (g&l&h&[T _]&_);lia.
Qed.
End PipelineRegisterWindow.
