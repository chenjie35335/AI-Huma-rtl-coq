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
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExLoadResponse.

From Huma Require Import HumaDutNpcDeepLdIqLsuStage HumaDutNpcDeepLdIqLsuPairs.
Import NpcDeepLdIqLsuStage NpcDeepLdIqLsuPairs.
From Huma Require Import HumaDutPipelineWriteReq.
Import PipelineWriteReq.
From Huma Require Import HumaDutPipelineWriteOwn.

From Huma Require Import HumaDutStore HumaDutPipelineRetryEntry HumaDutStqFastTypeQBHeldFeedback.

Module PipelineWriteDemand.
Import PipelineRetryEntry.
Lemma select d st i: observed d st -> (14<=i<18)%nat ->
 (i=17%nat -> flag st 177400=false) ->
 fresh st i=flag st (id (send (row i))).
Proof.
 intros H I N. destruct (PipelineWriteReq.checked _ I) as (_&_&_&_&_&_&_&_&F&R&_).
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ R)) as Y.
 assert (A:ev d st (prod i)=NativeStore.value 1 (Z.b2z (flag st (id (send (row i)))))).
 { unfold prod. destruct (Nat.eqb i 17) eqn:E;[|exact Y].
   apply Nat.eqb_eq in E;subst i. specialize (N eq_refl).
   assert (C:atwidth PipelineWriteOwn.owner 1 /\
      drives (L 177403 809 565) 1 (VExprCond (op PipelineWriteOwn.owner) (RV.lit 1 1) (op (send (row 17)))))
     by (vm_compute;repeat constructor;discriminate).
   pose proof (tap_bit _ _ H _ _ _ (proj1 C)) as V. change (flag st (id PipelineWriteOwn.owner)=false) in N. rewrite N in V.
   pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 1 _ ltac:(lia) (proj2 C) V ltac:(split;[lia|reflexivity])
     (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ R))) as X.
   pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ (proj2 C))) as W.
   unfold flag in W. rewrite X in W. exact W. }
 unfold fresh. apply (ReadRoute.bit_value d st).
 apply (compute _ _ H _ _ _ _ _ _ F). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
 unfold ev in A. rewrite A. destruct (flag st (id (send (row i))));reflexivity.
Qed.
Lemma ready init env s j i:DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 fresh (fst(s j)) i=true ->
 (i=17%nat /\ flag (fst(s j)) 177400=true) \/ valid (fst(s(S j))) i=true.
Proof.
 intros L I A.
 assert (U:(i=17%nat /\ flag (fst(s j)) 177400=true) \/ (i=17%nat -> flag (fst(s j)) 177400=false)).
 { destruct (Nat.eq_dec i 17), (flag (fst(s j)) 177400);intuition. }
 destruct U as [U|U];[left;exact U|].
 right. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 rewrite (select _ _ _ H I U) in A.
 destruct (PipelineWriteReq.checked _ I) as (_&_&_&_&_&_&_&_&_&R&B&C&_).
 unfold valid. rewrite (proj2 (proj2 (registers _ _ _ _ _ L I))).
 exact (proj1 (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ R B C A)).
Qed.
End PipelineWriteDemand.
