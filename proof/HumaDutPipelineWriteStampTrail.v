From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutExLoadResponse.
From Huma Require Import HumaDutCapture.
From Huma Require Import HumaDutStqFastTypeQBHeldFeedback.

From Huma Require Import HumaDutPipelineWriteReq.
Import PipelineWriteReq.
From Huma Require Import HumaDutPipelineWriteBits HumaDutPipelineWriteCause.
Import PipelineWriteBits.
From Huma Require Import HumaDutPipelineWriteValid.
Import PipelineWriteValid StqFastTypeQBHeldFeedback.
From Huma Require Import HumaDutPipelineWriteAgain.
From Huma Require Import HumaDutPipelineWriteInput HumaDutPipelineWriteFeedback HumaDutPipelineWriteHold.
Import PipelineWriteFeedback.

From Huma Require Import HumaDutPipelineWriteOwn HumaDutLdOwnerRead HumaDutPipelineEpoch
 HumaDutPipelineEpochAccess HumaDutPipelineWriteFourth HumaDutNpcDeepLdIqS2Address
 HumaDutNpcDeepLdIqS2Capture.
Import NpcDeepLdIqS2Address NpcDeepLdIqS2Capture.

From Huma Require Import HumaDutPipelineWriteStamp.
From Huma Require Import HumaDutPipelineRetryEntry.
Module PipelineWriteStampTrail.
Import PipelineWriteStamp.
Definition live st i q a e:=current st i q /\ queued st i=a /\ actual st i=e.
Definition held st i q a e:=delayed st i q /\ NpcDeepLdIqS2Address.pending st i=a /\ parked_tag st i=e.
Definition old st i q a e:=held st i q a e \/ (rewind st i=true /\ PipelineRetryEntry.issue st i=true) /\ live st i q a e.
Lemma active_prior init env s j i q a e:
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat -> live (fst(s(S j))) i q a e ->
 (0<j)%nat /\ ((launch (fst(s j)) (fst(s(S j))) i q /\ physical (fst(s(S j))) i=a /\ word (fst(s(S j))) (LdOwnerRead.ff q 3)=e /\ flag (fst(s j)) (id (gate (row i)))=true) \/ old (fst(s j)) i q a e).
Proof.
 intros L I [[C P] [X Val]]. destruct (PipelineWriteFeedback.verify _ I) as (F&A&B&D&E&G).
 destruct (PipelineWriteValid.active _ _ _ _ _ _ _ L I F C P) as [J W]. split;[exact J|].
 destruct (requested _ _ _ _ _ _ L I P) as [Y M]. rewrite Y in X.
 rewrite (feedback _ _ _ _ _ _ L I P) in Val.
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (flag (fst(s j)) (id (gate (row i)))) eqn:K.
 - left. split.
   + destruct (PipelineWriteCause.accepted _ _ _ _ _ _ L I P) as [T|[Z _]];[exact T|congruence].
   + split;[rewrite (physical_next _ _ _ _ _ L I),<-(owned _ _ _ _ H I M K);exact X|].
     split;[|reflexivity]. rewrite (pla_value _ _ _ H I (PipelineWriteFourth.actual _ _ _ _ _ _ L I P K) K) in Val.
     destruct (PipelineWriteCause.accepted _ _ _ _ _ _ L I P) as [[_ [_ A0]]|[Z _]];[|congruence].
     rewrite <- A0,<- (PipelineEpoch.fired _ _ _ _ _ L I).
     destruct (PipelineEpochAccess.checked _ I) as (_&_&_&_&_&_&_&_&Cap).
     exact (eq_trans (Capture.capture _ _ _ H U _ _ _ Cap) Val).
 - right. destruct (checked _ I) as (_&_&_&N&T&V&Y0&Y1&R&_).
   destruct (PipelineWriteOwn.supply _ _ _ H I) as (b&v&_&Z&_).
   rewrite (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) N
     (tap_bit _ _ H _ _ _ (width_of _ _ _ R)) Z (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ T))),K,
     (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) T
     (tap_bit _ _ H _ _ _ V) (PhysicalPc.get _ _ H _ _ _ _ Y0) (PhysicalPc.get _ _ H _ _ _ _ Y1)) in M,Val.
   rewrite (request_data _ _ _ H I),K in X.
   destruct (flag (fst(s j)) (id (parked (row i)))) eqn:Q.
   + left. exact (conj (conj (PipelineWriteAgain.park _ _ _ H I Q) M) (conj X Val)).
   + right. destruct (split_or _ _ H _ _ _ A (width_of _ _ _ B) (width_of _ _ _ D) W) as [T0|T0].
     * destruct (split_or _ _ H _ _ _ B (width_of _ _ _ R) V T0);congruence.
     * destruct (PipelineWriteAgain.replay _ _ _ H I (proj2 (high _ _ H _ _ _ D E G T0))) as [V0 Z0].
       exact (conj (conj Z0 (proj2 (high _ _ H _ _ _ D E G T0))) (conj (conj V0 M) (conj X Val))).
Qed.
Lemma saved_prior init env s j i q a e:
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat -> held (fst(s(S j))) i q a e ->
 (0<j)%nat /\ old (fst(s j)) i q a e.
Proof.
 intros L I [[C P] [X0 Val]]. rewrite (parked_next _ _ _ _ _ L I) in X0. unfold start in X0. unfold parked_tag in Val.
 destruct (PipelineWriteHold.verify _ I) as (F&_&_&_&_&_&_&_&_&_&A&_&B&G).
 destruct (PipelineWriteInput.queued _ _ _ _ _ _ L I F C) as [J [X W]].
 split;[exact J|]. destruct (PipelineWriteInput.current _ _ _ _ (DutEdge.previous _ _ _ _ L) X) as [z [O [R T]]].
 pose proof (PipelineWriteHold.step _ _ _ O R T I W) as V.
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 pose proof (Capture.capture _ _ _ H U _ _ _ G) as M.
 change (word (fst(s(S j))) (id (saved i))=word (fst(s j)) (id (PipelineWriteHold.save (PipelineWriteHold.wires i)))) in M.
 destruct (checked _ I) as (_&_&_&_&_&_&D&E&_).
 rewrite M,(ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) B
  (tap7 _ _ _ _ H I A) (PhysicalPc.get _ _ H _ _ _ _ E) (PhysicalPc.get _ _ H _ _ _ _ D)) in P,Val.
 unfold start in V. destruct (nthBit (fst(s j)) (id rise) i) eqn:Z.
 - right. destruct (PipelineWriteAgain.repark _ _ _ H I Z) as [Y K].
   exact (conj (conj K (PipelineWriteValid.exposed _ _ _ _ H I (proj1 (PipelineWriteAgain.verify _ I)) Z)) (conj (conj Y P) (conj X0 Val))).
 - left. destruct V as [V|V];[discriminate V|exact (conj (conj V P) (conj X0 Val))].
Qed.
End PipelineWriteStampTrail.
