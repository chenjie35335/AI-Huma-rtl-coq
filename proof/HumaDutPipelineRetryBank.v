From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutStqFastTypeQBHeldFeedback.

Import StqFastTypeQBHeldFeedback.
From Huma Require Import HumaDutPipelineRetryPins.
From Huma Require Import HumaDutPipelineRetryEntry.
Import PipelineRetryPins PipelineRetryEntry.

From Huma Require Import HumaDutPipelineRetryLower.
Import PipelineRetryLower.
From Huma Require Import HumaDutNpcDeepLdIqS2Bank HumaDutNpcDeepLdIqS2Priority.
Module PipelineRetryBank.
Definition fillrow:=t (p 185709 156 770) 26 0.
Definition same st i:=pick st 4 fillrow=NpcDeepLdIqS2Bank.bank st i.
Lemma shapes i:(14<=i<18)%nat ->
 proper 4 fillrow /\ proper 4 (NpcDeepLdIqS2Bank.field i) /\
 drives (bank (lane i)) 1 (VExprBinOp VBinEq (tap_expr 4 fillrow) (tap_expr 4 (NpcDeepLdIqS2Bank.field i))).
Proof.
 intro I. assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;
 vm_compute;repeat constructor;discriminate.
Qed.
Section Gates.
Variables d st:State.
Hypothesis H:observed d st.
Lemma matching i:(14<=i<18)%nat -> flag st (id (hazard (lane i)))=true ->
 flag st 185496=true /\ flag st 177699=true /\ same st i.
Proof.
 intros I X. destruct (verified i I) as (_&_&_&_&_&_&_&_&V&D&_).
 destruct wiring as [M [U [Z0 _]]]. destruct (high _ _ H _ _ _ D (width_of _ _ _ Z0) V X) as [R Y].
 destruct (high _ _ H _ _ (p 177699 286 137) Z0 M U R) as [K W].
 destruct (shapes _ I) as [A [B E]].
 pose proof (ReadRoute.bit_value _ _ _ _ (NpcDeepLdIqS2Priority.equal _ _ H _ 4 _ _ _ _ E
   (Bus.good_tap _ _ H 4 _ ltac:(lia) A) (Bus.good_tap _ _ H 4 _ ltac:(lia) B))) as P.
 rewrite Y in P. split;[exact K|]. split;[exact W|]. apply Z.eqb_eq. symmetry. exact P.
Qed.
Lemma compete i n:(14<=i<18)%nat -> loses st i n ->
 NpcDeepLdIqS2Bank.bank st (other i n)=NpcDeepLdIqS2Bank.bank st i.
Proof.
 intros I (_&R&B&_). assert (N:(n<3)%nat) by (unfold other in R;destruct (Nat.ltb (n+14) i);lia).
 rewrite (NpcDeepLdIqS2Priority.blocked _ _ H i n I N) in B.
 apply andb_true_iff in B as [B _]. apply andb_true_iff in B as [_ B]. exact (proj1 (Z.eqb_eq _ _) B).
Qed.
End Gates.
End PipelineRetryBank.
