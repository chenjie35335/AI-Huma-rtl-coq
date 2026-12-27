From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From Huma Require Import HumaDutPriority HumaDutStqFastTypeQNoA HumaDutRobDonePhysical.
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

From Huma Require Import HumaDutPipelineRegisterReference.
From Huma Require Import HumaDutRobDonePhysical.
From Huma Require Import HumaDutWbRobTransition HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineIqRead.

From Huma Require Import HumaDutNpcDeepLdIqBusyWindow HumaDutNpcDeepLdIqLsuStable.
Module PipelineLsuRead.
Import NpcDeepLdIqBusyWindow WbRob WbRobNonzero WbRobTransition StqFastTypeQBHeldSelectAlu PipelineRegisterReference.
Section Dispatch.
Variable prior:(nat->IFF)->nat->nat->nat->nat->Prop.
Hypothesis age:forall s p n u q,prior s p n u q->(0<q<p)%nat.
Definition requested (s:nat->IFF) k i x :=
 let n:=RobPhysical.index (fst(s k)) i in
 forall t m,allocated_lane s k n t m ->
 forall p,(S(S t)<=p<k)%nat -> clears s p n ->
 forall u,(u<6)%nat -> enabled (fst(s p)) (win u)=true -> rob_idx (fst(s p)) (win u)=Z.of_nat n ->
 forall q, prior s p n u q ->
 GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 forall b,let v:=version (fst(s k)) k i x b in 0<snd v<128 ->
 condition s k i x t q b (snd v) \/
 (current s k /\ NpcDeepLdIqLsuStable.stable s (S t) q (snd v) (fst v)).
Lemma include_requests s k i x : NpcDeepLdIqBusyWindow.requested prior s k i x -> requested s k i x.
Proof.
 intros D t m A p P Cl u U En Y q Q G b v V. left. exact (D t m A p P Cl u U En Y q Q G b V).
Qed.
Theorem wake init env s k i x :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 requested s k i x -> PipelineIqRead.extended prior s k i x.
Proof.
 intros L E R D t m A p P Cl u U En Y q Q G b v V.
 destruct (D t m A p P Cl u U En Y q Q G b V) as [B|[N S0]].
 - pose proof (age _ _ _ _ _ Q) as Age.
   destruct (NpcDeepLdIqBusyWindow.source init env s k i x t m u q b L E R A ltac:(lia) G V B) as [N H].
   exact (conj N (or_intror H)).
 - exact (conj (extend _ _ _ _ L R N) (or_introl S0)).
Qed.
End Dispatch.
Definition reduce := PipelineIqRead.reduce_full.
Definition inputs := requested StqFastTypeQBHeldRelay.prior.
Definition normal := wake StqFastTypeQBHeldRelay.prior (fun _ _ _ _ _ X=>proj1 X).
Definition register := reduce StqFastTypeQBHeldRelay.prior (fun _ _ _ _ _ X=>proj1 X).
End PipelineLsuRead.
