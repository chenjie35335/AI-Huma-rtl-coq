From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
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
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExLoadBits HumaDutExLoadResponse HumaDutStqFastTypeQBHeldFeedback.

Import StqFastTypeQBHeldFeedback.
From Huma Require Import HumaDutPipelineRetryPins.

Import PipelineRetryPins.

From Huma Require Import HumaDutPipelineRetryCause.

Import ExLoadBits.
From Huma Require Import HumaDutPipelineFillMshr.
Import PipelineFillMshr.
From Huma Require Import HumaDutPipelineFillBits.
Import PipelineFillBits.
Module PipelineFillAccept.
Section View.
Variables d st:State.
Hypothesis H:observed d st.
Lemma acquired:flag st 185488=true -> exists i, 0<=i<8 /\ marked st ticket i=true.
Proof.
 intro X. destruct routes as (_&_&_&_&_&_&_&A&R&T&_).
 pose proof (proj2 (high _ _ H _ _ _ T (width_of _ _ _ A) (width_of _ _ _ R) X)) as B.
 destruct gates as (_&_&_&_&_&_&_&W&_).
 destruct (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ W)) as [U V].
 assert (N:word st (id ticket)<>0).
 { intro Z0. rewrite Z0 in V.
   assert (K:PhysicalGuard.read d st (id ticketed) false).
   { apply (Frame.compute _ _ H _ _ _ _ _ _ R). unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr sfbits].
     unfold rd in V. rewrite V. reflexivity. }
   rewrite (ReadRoute.bit_value _ _ _ _ K) in B. discriminate B. }
 assert (P:0<word st (id ticket)) by lia.
 exists (Z.log2 (word st (id ticket))). split;[split;[apply Z.log2_nonneg|apply (proj1 (Z.log2_lt_pow2 _ _ P));exact (proj2 U)]|exact (Z.bit_log2 _ P)].
Qed.
Lemma selected i:0<=i<8 -> marked st ticket i=true ->
 word st 268484=i /\ marked st table i=true /\ marked st nofill i=false.
Proof.
 intros I X. destruct gates as (A&B&_&_&S0&C&N&T&_).
 destruct routes as (_&V&F&_).
 rewrite (land _ _ H _ _ _ _ I (width_of _ _ _ C) (width_of _ _ _ N) T),
  (lnot _ _ H _ _ _ I F N) in X. apply andb_true_iff in X as [P Q]. apply negb_true_iff in Q.
 unfold marked in P.
 rewrite (ExLoadBits.drive _ _ H _ 8 _ _ ltac:(lia) C (conjunction _ _ _ _ _ _ _ (read _ _ H _ (width_of _ _ _ S0)) (group_read _ _ H _ B)) i I) in P.
 apply andb_true_iff in P as [U _].
 rewrite (ExLoadBits.drive _ _ H _ 8 _ _ ltac:(lia) S0 (conjunction _ _ _ _ _ _ _ (group_read _ _ H _ A) (read _ _ H _ V)) i I),
   (lane_of _ _ H _ _ I A) in U.
 apply andb_true_iff in U as [E Y]. exact (conj (encoded _ _ H _ I E) (conj Y Q)).
Qed.
Lemma after i:0<=i<8 -> marked st table i=true ->
 (marked st nofill i=false \/ flag st 271377=true) -> marked st after_nf i=true.
Proof.
 intros I V N. destruct gates as (_&_&_&_&_&C&_&_&D&F&G&K&T&_).
 destruct routes as (_&X&Y&_).
 rewrite (land _ _ H _ _ _ _ I X (width_of _ _ _ K) T),
  (lnot _ _ H _ _ _ I (width_of _ _ _ F) K),V,andb_true_l.
 unfold marked.
 rewrite (ExLoadResponse.conditional _ _ H _ 8 _ _ _ _ _ 0 ltac:(lia) F
   (tap_bit _ _ H _ _ _ G) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ D)) ltac:(split;[lia|reflexivity])).
 destruct (flag st (id drop_nf)) eqn:Q;[|unfold test;rewrite Z.bits_0;reflexivity].
 change (negb (marked st discard i)=true).
 rewrite (land _ _ H _ _ _ _ I (width_of _ _ _ C) Y D).
 destruct N as [N|N];[rewrite N,andb_false_r;reflexivity|].
 exfalso. destruct routes as (_&_&_&Z0&_&P&A&B&_).
 assert (M:drives drop_nf 1 (la (op ready) (node 185481)) /\ atwidth (p 185481 120 184) 1)
 by (vm_compute;repeat constructor;discriminate).
 pose proof (proj1 (high _ _ H _ _ (p 185481 120 184) (proj1 M) (width_of _ _ _ B) (proj2 M) Q)) as E.
 pose proof (proj1 (high _ _ H _ _ (p 268485 871 1222) B (width_of _ _ _ A) P E)) as W.
 rewrite (ReadRoute.bit_value _ _ _ _ (PipelineRetryCause.invert _ _ H _ _ _ A (tap_bit _ _ H _ _ _ Z0))) in W.
 change (negb (flag st 271377)=true) in W. rewrite N in W. discriminate W.
Qed.
End View.
End PipelineFillAccept.
