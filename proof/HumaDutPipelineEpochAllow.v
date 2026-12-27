From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import ReadZero LoadLogic.

From Huma Require Import HumaDutPipelineWriteBits HumaDutPipelineWriteValid.
Import PipelineWriteBits PipelineWriteValid.
From Huma Require Import HumaDutPipelineRetryPins.
From Huma Require Import HumaDutPipelineRetryEntry.
Import PipelineRetryPins PipelineRetryEntry.

From Huma Require Import HumaDutPipelineWriteReq HumaDutReadRoute HumaDutStqFastTypeQBHeldFeedback
 HumaDutGuard.

From Huma Require Import HumaDutBus HumaDutPipelineWriteOwn.
Module PipelineEpochAllow.
From Huma Require Import HumaDutStore.
Import NativeStore Bus Frame PipelineWriteReq.
Definition allow i:=match i with
 |14%nat=>p 114344 802 427 |15%nat=>p 114358 803 39 |16%nat=>p 114373 803 43
 |_=>p 114388 805 153 end.
Definition awake i:=p (match i with |14%nat=>114345 |15%nat=>114359 |16%nat=>114374 |_=>114389 end) 13 (Z.of_nat i+402).
Lemma pins i:(14<=i<18)%nat ->
 drives (l1 (row i)) 1 (la (op (allow i)) (op (awake i))) /\ atwidth (allow i) 1 /\
 drives (awake i) 1 (VExprUniOp VUniNot (tap_expr 1 (line7 oldV i))) /\ proper 1 (line7 oldV i).
Proof.
 intros I. assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;
 vm_compute;repeat constructor;discriminate.
Qed.
Lemma valid d st i:observed d st -> (14<=i<18)%nat -> (i=17%nat -> flag st 177400=false) ->
 fresh st i=true -> flag st (id (send (row i)))=true.
Proof.
 intros H I C F.
 destruct (PipelineWriteReq.checked _ I) as (_&_&_&_&_&_&_&_&X&Y&_).
 assert (A:ev d st (prod i)=value 1 (Z.b2z (flag st (id (send (row i)))))).
 { pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ Y)) as E.
   unfold prod. destruct (Nat.eqb i 17) eqn:T;[|exact E].
   apply Nat.eqb_eq in T. subst i.
   assert (G:drives (L 177403 809 565) 1 (VExprCond (op PipelineWriteOwn.owner) (RV.lit 1 1) (op (send (row 17)))) /\ atwidth PipelineWriteOwn.owner 1)
    by (vm_compute;repeat constructor;discriminate).
   destruct G as [G K]. apply (Frame.compute _ _ H _ _ _ _ _ _ G).
   pose proof (tap_bit _ _ H _ _ _ K) as R.
   assert (P:flag st (id PipelineWriteOwn.owner)=false) by (apply C;reflexivity).
   rewrite P in R. unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr]. unfold rd in R,E. rewrite R,E.
   destruct (flag st _);reflexivity. }
 assert (T:PhysicalGuard.read d st (id (gate (row i))) (flag st (id (send (row i))))).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ X). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
   unfold ev in A. rewrite A. destruct (flag st (id (send (row i))));reflexivity. }
 exact (eq_trans (eq_sym (ReadRoute.bit_value _ _ _ _ T)) F).
Qed.
Theorem free d st i:observed d st -> (14<=i<18)%nat -> (i=17%nat -> flag st 177400=false) ->
 fresh st i=true -> waiting st i=false.
Proof.
 intros H I C F. destruct (PipelineWriteReq.checked _ I) as (_&_&_&_&_&_&_&_&_&M&N&O&_).
 destruct (pins _ I) as (B&X&Y&V).
 pose proof (proj2 (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ M N O (valid _ _ _ H I C F))) as U.
 pose proof (proj2 (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ B X (width_of _ _ _ Y) U)) as W.
 assert (T:PhysicalGuard.read d st (id (awake i)) (negb (waiting st i))).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ Y). pose proof (tap7 _ _ _ _ H I V) as A.
   unfold ev,RV.resize,RV.cast in *. cbn [evalExpr] in *. rewrite A. unfold waiting.
   destruct (nthBit st _ _);reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ T) in W. now apply negb_true_iff.
Qed.
End PipelineEpochAllow.
