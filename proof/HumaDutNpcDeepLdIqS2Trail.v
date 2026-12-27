From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutExLoadResponse.

From Huma Require Import HumaDutStqFastTypeQBHeldFeedback.

From Huma Require Import HumaDutPipelineWriteReq.
Import PipelineWriteReq.
From Huma Require Import HumaDutTrace HumaDutEdge HumaDutCapture HumaDutPipelineWriteFeedback
 HumaDutPipelineWriteAgain.
Import HumaNative.

From Huma Require Import HumaDutPipelineWriteValid HumaDutPipelineWriteOwn HumaDutPipelineWriteBits
 HumaDutPipelineWriteCause HumaDutPipelineWriteInput HumaDutPipelineWriteHold.
Import PipelineWriteBits PipelineWriteValid PipelineWriteFeedback.

From Huma Require Import HumaDutNpcDeepLdIqS2Address HumaDutNpcDeepLdIqS2Capture.
Module NpcDeepLdIqS2Trail.
Import NpcDeepLdIqS2Address NpcDeepLdIqS2Capture StqFastTypeQBHeldFeedback.
Definition live st i q a:=current st i q /\ queued st i=a.
Definition held st i q a:=delayed st i q /\ pending st i=a.
Definition old st i q a:=held st i q a \/ rewind st i=true /\ live st i q a.
Lemma active_prior init env s j i q a:
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat -> live (fst(s(S j))) i q a ->
 (0<j)%nat /\ ((launch (fst(s j)) (fst(s(S j))) i q /\ physical (fst(s(S j))) i=a) \/ old (fst(s j)) i q a).
Proof.
 intros L I [[C P] X]. destruct (PipelineWriteFeedback.verify _ I) as (F&A&B&D&E&G).
 destruct (PipelineWriteValid.active _ _ _ _ _ _ _ L I F C P) as [J W]. split;[exact J|].
 destruct (requested _ _ _ _ _ _ L I P) as [Y M]. rewrite Y in X.
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (flag (fst(s j)) (id (gate (row i)))) eqn:K.
 - left. split.
   + destruct (PipelineWriteCause.accepted _ _ _ _ _ _ L I P) as [T|[Z _]];[exact T|congruence].
   + rewrite (physical_next _ _ _ _ _ L I),<-(owned _ _ _ _ H I M K). exact X.
 - right. destruct (checked _ I) as (_&_&_&N&T&V&Y0&Y1&R&_).
   destruct (PipelineWriteOwn.supply _ _ _ H I) as (b&v&_&Z&_).
   rewrite (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) N
     (tap_bit _ _ H _ _ _ (width_of _ _ _ R)) Z (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ T))),K,
     (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) T
     (tap_bit _ _ H _ _ _ V) (PhysicalPc.get _ _ H _ _ _ _ Y0) (PhysicalPc.get _ _ H _ _ _ _ Y1)) in M.
   rewrite (request_data _ _ _ H I),K in X.
   destruct (flag (fst(s j)) (id (parked (row i)))) eqn:Q.
   + left. exact (conj (conj (PipelineWriteAgain.park _ _ _ H I Q) M) X).
   + right. destruct (split_or _ _ H _ _ _ A (width_of _ _ _ B) (width_of _ _ _ D) W) as [T0|T0].
     * destruct (split_or _ _ H _ _ _ B (width_of _ _ _ R) V T0);congruence.
     * destruct (PipelineWriteAgain.replay _ _ _ H I (proj2 (high _ _ H _ _ _ D E G T0))) as [V0 Z0].
       exact (conj Z0 (conj (conj V0 M) X)).
Qed.
Lemma saved_prior init env s j i q a:
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat -> held (fst(s(S j))) i q a ->
 (0<j)%nat /\ old (fst(s j)) i q a.
Proof.
 intros L I [[C P] X0]. rewrite (parked_next _ _ _ _ _ L I) in X0. unfold start in X0.
 destruct (PipelineWriteHold.verify _ I) as (F&_&_&_&_&_&_&_&_&_&A&_&B&G).
 destruct (PipelineWriteInput.queued _ _ _ _ _ _ L I F C) as [J [X W]].
 split;[exact J|]. destruct (PipelineWriteInput.current _ _ _ _ (DutEdge.previous _ _ _ _ L) X) as [e [O [R T]]].
 pose proof (PipelineWriteHold.step _ _ _ O R T I W) as V.
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 pose proof (Capture.capture _ _ _ H U _ _ _ G) as M.
 change (word (fst(s(S j))) (id (saved i))=word (fst(s j)) (id (PipelineWriteHold.save (PipelineWriteHold.wires i)))) in M.
 destruct (checked _ I) as (_&_&_&_&_&_&D&E&_).
 rewrite M,(ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) B
  (tap7 _ _ _ _ H I A) (PhysicalPc.get _ _ H _ _ _ _ E) (PhysicalPc.get _ _ H _ _ _ _ D)) in P.
 unfold start in V. destruct (nthBit (fst(s j)) (id rise) i) eqn:Z.
 - right. destruct (PipelineWriteAgain.repark _ _ _ H I Z) as [Y K].
   exact (conj K (conj (conj Y P) X0)).
 - left. destruct V as [V|V];[discriminate V|exact (conj (conj V P) X0)].
Qed.
End NpcDeepLdIqS2Trail.
