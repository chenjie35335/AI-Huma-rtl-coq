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
From Huma Require Import HumaDutStqFastTypeQBHeldFeedback HumaDutRobFlags.

From Huma Require Import HumaDutPipelineWriteCache HumaDutPipelineWritePort.
Import PipelineWriteCache PipelineWritePort.
From Huma Require Import HumaDutPipelineWriteReq.
Import PipelineWriteReq.
From Huma Require Import HumaDutPipelineWriteCause.

From Huma Require Import HumaDutPipelineWriteValid.
Import PipelineWriteValid StqFastTypeQBHeldFeedback.
From Huma Require Import HumaDutPipelineWriteAgain.
From Huma Require Import HumaDutPipelineWriteInput HumaDutPipelineWriteFeedback HumaDutPipelineWriteHold.
Import PipelineWriteFeedback.

From Huma Require Import HumaDutPipelineWritePark HumaDutPipelineWriteSilent HumaDutPipelineWriteFourth.
From Huma Require Import HumaDutPipelineWriteOwn.
Module PipelineWriteHandoff.
Definition asleep st i q:=current st i q /\ flag st (id (hit i))=false.
Definition kept st i q:=delayed st i q \/ asleep st i q.
Definition fresh st aft i q:=launch st aft i q /\ (i=17%nat -> flag st 177400=false).
Lemma parked_low init env s j i:
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat -> waiting (fst(s(S j))) i=true ->
 flag (fst(s j)) (id (parked (row i)))=false /\ (start (fst(s j)) i=true \/ waiting (fst(s j)) i=true).
Proof.
 intros L I C.
 destruct (PipelineWriteInput.queued _ _ _ _ _ _ L I (proj1 (PipelineWriteHold.verify _ I)) C) as [_ [P F]].
 destruct (PipelineWriteInput.current _ _ _ _ (DutEdge.previous _ _ _ _ L) P) as [d [H [R T]]].
 split;[|exact (PipelineWriteHold.step _ _ _ H R T I F)].
 destruct (PipelineWriteHold.verify _ I) as (_&A&B&C0&D&E&G&M&N&Z&J&K&_).
 unfold PipelineWriteHold.test in A,B,C0. unfold PipelineWriteHold.dummy in D,G,M.
 rewrite (PipelineWriteInput.yes _ _ H R _ _ _ _ _ A D (width_of _ _ _ E) T) in F.
 unfold flag in F. rewrite (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 0 _ ltac:(lia) E
   (tap_bit _ _ H _ _ _ Z) ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ G))) in F.
 destruct (flag (fst(s j)) (id (parked (row i)))) eqn:V;[discriminate F|].
 reflexivity.
Qed.
Lemma source init env s j i q:
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat -> current (fst(s(S j))) i q ->
 (0<j)%nat /\ (fresh (fst(s j)) (fst(s(S j))) i q \/
   (waiting (fst(s(S j))) i=false /\ kept (fst(s j)) i q)).
Proof.
 intros L I [C P]. destruct (PipelineWriteFeedback.verify _ I) as (F&A&B&D&E&G).
 destruct (PipelineWriteValid.active _ _ _ _ _ _ _ L I F C P) as [J W]. split;[exact J|].
 destruct (flag (fst(s j)) (id (gate (row i)))) eqn:K.
 - left. split;[|exact (PipelineWriteFourth.actual _ _ _ _ _ _ L I P K)].
   destruct (PipelineWriteCause.accepted _ _ _ _ _ _ L I P) as [X|[Y _]];[exact X|congruence].
 - right. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
   destruct (checked _ I) as (FF&X&Y&BB&CC&M&N&O&R&_).
   pose proof (Capture.capture _ _ _ H U _ _ _ FF) as Q.
   change (word (fst(s(S j))) (id (slot i))=word (fst(s j)) (id (data (row i)))) in Q.
   rewrite Q,(ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ 2147483648 _ ltac:(lia) X
     (RobFlags.bit_at _ _ H _ Y) ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ BB))) in P.
   destruct (pick (fst(s j)) 1 (pf i)=?1).
   { exfalso. assert (D0:~packet 2147483648 q) by (intros [Z _];vm_compute in Z;discriminate). exact (D0 P). }
   destruct (PipelineWriteOwn.supply _ _ _ H I) as (a&b&V&Z&_).
   rewrite (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) BB
      (tap_bit _ _ H _ _ _ (width_of _ _ _ R)) Z (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ CC))),K in P.
   change (packet (word (fst(s j)) (id (PipelineWriteReq.back (row i)))) q) in P.
   rewrite (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) CC
      (tap_bit _ _ H _ _ _ M) (PhysicalPc.get _ _ H _ _ _ _ N) (PhysicalPc.get _ _ H _ _ _ _ O)) in P.
   destruct (flag (fst(s j)) (id (parked (row i)))) eqn:V1.
   + split.
     * destruct (waiting (fst(s(S j))) i) eqn:J0;[|reflexivity].
       rewrite (proj1 (parked_low _ _ _ _ _ L I J0)) in V1. discriminate V1.
     * left. exact (conj (PipelineWriteAgain.park _ _ _ H I V1) P).
   + destruct (split_or _ _ H _ _ _ A (width_of _ _ _ B) (width_of _ _ _ D) W) as [Z0|Z0].
     * destruct (split_or _ _ H _ _ _ B (width_of _ _ _ R) M Z0);congruence.
     * pose proof (proj2 (high _ _ H _ _ _ D E G Z0)) as F0.
       destruct (PipelineWriteSilent.rejected _ _ _ H I F0) as [J1 J2].
       split.
       -- destruct (waiting (fst(s(S j))) i) eqn:J0;[|reflexivity].
          destruct (proj2 (parked_low _ _ _ _ _ L I J0)) as [J3|J3];
            [rewrite (PipelineWritePark.cancel _ _ _ H I Z0) in J3|rewrite J1 in J3];discriminate J3.
       -- right. exact (conj (conj (proj1 (PipelineWriteAgain.replay _ _ _ H I F0)) P) J2).
Qed.
End PipelineWriteHandoff.
