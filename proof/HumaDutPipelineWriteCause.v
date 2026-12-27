From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExLoadResponse.
From Huma Require Import HumaDutCapture.
From Huma Require Import HumaDutRobFlags.

From Huma Require Import HumaDutPipelineWriteCache HumaDutPipelineWritePort HumaDutNpcDeepLdIqLsuStage HumaDutNpcDeepLdIqLsuValid HumaDutNpcDeepLdIqLsuPairs.
Import NpcDeepLdIqLsuStage NpcDeepLdIqLsuValid NpcDeepLdIqLsuPairs PipelineWriteCache PipelineWritePort.
From Huma Require Import HumaDutPipelineWriteReq.
Import PipelineWriteReq.
From Huma Require Import HumaDutPipelineWriteOwn.
Module PipelineWriteCause.
Definition retry st i q:=flag st (id (gate (row i)))=false /\
 packet (if flag st (id (parked (row i))) then word st (id (saved i)) else word st (id (slot i))) q.
Lemma issue d st i q:observed d st -> (14<=i<18)%nat ->
 packet (word st (id (data (row i)))) q ->
 (flag st (id (send (row i)))=true /\ flag st (id (enabled (line i)))=true /\ pick st 6 (entry (line1 i))=q) \/ retry st i q.
Proof.
 intros H I P. destruct (checked _ I) as (_&X&Y&B&C&D&E&G&F&_).
 pose proof (RobFlags.bit_at _ _ H _ Y) as W.
 rewrite (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ 2147483648 _ ltac:(lia) X W
    ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ B))) in P.
 destruct (pick st 1 (pf i)=?1).
 { exfalso. assert (D0:~packet 2147483648 q) by (intros [T _];vm_compute in T;discriminate). exact (D0 P). }
 destruct (PipelineWriteOwn.supply _ _ _ H I) as (a&b&A&K&N).
 assert (T:PhysicalGuard.read d st (id (gate (row i))) a).
 { apply (compute _ _ H _ _ _ _ _ _ F). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
   unfold ev in A. rewrite A. destruct a;reflexivity. }
 rewrite (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) B T K
  (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ C))) in P.
 destruct a.
 - left;exact (N eq_refl q P).
 - right. split;[exact (ReadRoute.bit_value _ _ _ _ T)|].
   rewrite (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) C
    (tap_bit _ _ H _ _ _ D) (PhysicalPc.get _ _ H _ _ _ _ E) (PhysicalPc.get _ _ H _ _ _ _ G)) in P. exact P.
Qed.
Theorem accepted init env s j i q:
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat -> packet (word (fst(s(S j))) (id (slot i))) q ->
 (flag (fst(s j)) (id (send (row i)))=true /\ valid (fst(s(S j))) i=true /\ address (fst(s(S j))) i=q) \/ retry (fst(s j)) i q.
Proof.
 intros L I X.
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 pose proof (Capture.capture _ _ _ H U _ _ _ (proj1 (checked _ I))) as E.
 change (word (fst(s(S j))) (id (slot i))=word (fst(s j)) (id (data (row i)))) in E.
 rewrite E in X. unfold valid,address.
 destruct (registers _ _ _ _ _ L I) as [Z [_ Y]]. rewrite Y,Z. exact (issue _ _ _ _ H I X).
Qed.
Theorem origin init env s j i q:
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat -> packet (word (fst(s(S j))) (id (slot i))) q ->
 (valid (fst(s(S j))) i=true /\ address (fst(s(S j))) i=q) \/ retry (fst(s j)) i q.
Proof.
 intros L I P. destruct (accepted _ _ _ _ _ _ L I P) as [[_ A]|A];auto.
Qed.
End PipelineWriteCause.
