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

From Huma Require Import HumaDutArbBus.
From Huma Require Import HumaDutExMulCapture.
From Huma Require Import HumaDutStqFastTypeQBHeldFeedback.

Import ExMulCapture.
From Huma Require Import HumaDutPipelineWriteCache.
Import PipelineWriteCache.
From Huma Require Import HumaDutPipelineWriteReq.
Import PipelineWriteReq.
From Huma Require Import HumaDutPipelineWriteBits.
Import PipelineWriteBits.
From Huma Require Import HumaDutPipelineWriteValid.
Import PipelineWriteValid StqFastTypeQBHeldFeedback.
Module PipelineWriteAgain.
Record pins:=R { retry:link; hot:link; free:link; pair:link; inv:link; first:link; last:link; raw:link; good:link }.
Definition wires (i:nat):=match i with
 |14%nat=>R (L 177534 102 226) (L 177532 66 33) (L 177533 13 422) (L 177530 15 273) (L 177531 15 281) (L 184885 67 60) (L 184887 110 530) (L 184884 15 1003) (L 177570 803 742)
 |15%nat=>R (L 177540 102 227) (L 177538 66 34) (L 177539 13 423) (L 177535 15 274) (L 177537 15 283) (L 184951 67 61) (L 184953 110 531) (L 184950 15 1005) (L 177583 804 88)
 |16%nat=>R (L 177545 102 228) (L 177543 66 35) (L 177544 13 424) (L 177541 15 275) (L 177542 15 285) (L 185017 67 62) (L 185019 110 532) (L 185016 15 1007) (L 177598 804 90)
 |_=>R (L 177551 102 229) (L 177549 66 36) (L 177550 13 425) (L 177546 15 276) (L 177548 15 287) (L 185085 67 63) (L 185087 110 533) (L 185084 15 1009) (L 177614 811 90)
 end.
Definition layout i:=let p:=wires i in
 ArbBus.field resend (Z.of_nat i-14) 1=Some (Some (direct (retry p) 1)) /\
 drives (retry p) 1 (la (op (hot p)) (op (free p))) /\ atwidth (free p) 1 /\
 drives (hot p) 1 (la (op (pair p)) (op (inv p))) /\ atwidth (inv p) 1 /\
 drives (pair p) 1 (la (tap_expr 1 (line7 slotV i)) (tap_expr 1 (line7 retryV i))) /\
 proper 1 (line7 slotV i) /\ proper 1 (line7 retryV i) /\ proper 1 (line7 oldV i) /\
 drives (hit i) 1 (la (op (first p)) (op (last p))) /\ atwidth (last p) 1 /\
 drives (first p) 1 (la (tap_expr 1 (line7 slotV i)) (op (raw p))) /\ atwidth (raw p) 1 /\
 drives (parked (row i)) 1 (la (op (good p)) (tap_expr 1 (line7 oldV i))) /\ atwidth (good p) 1.
Lemma verify i:(14<=i<18)%nat -> layout i.
Proof.
 intro I. assert (A:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
 destruct A as [->|[->|[->| ->]]];vm_compute;repeat constructor;discriminate.
Qed.
Lemma replay d st i: observed d st -> (14<=i<18)%nat ->
 flag st (id (retry (wires i)))=true -> busy st i=true /\ rewind st i=true.
Proof.
 intros H I X. destruct (verify _ I) as (_&A&B&C&D&E&F&G&_).
 pose proof (proj1 (high _ _ H _ _ _ A (width_of _ _ _ C) B X)) as T.
 pose proof (proj1 (high _ _ H _ _ _ C (width_of _ _ _ E) D T)) as W.
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ E
   (tap7 _ _ _ _ H I F) (tap7 _ _ _ _ H I G))) in W. exact (andb_prop _ _ W).
Qed.
Lemma repark d st i:observed d st -> (14<=i<18)%nat -> start st i=true -> busy st i=true /\ rewind st i=true.
Proof.
 intros H I F. exact (replay _ _ _ H I (exposed _ _ _ _ H I (proj1 (verify _ I)) F)).
Qed.
Lemma active d st i:observed d st -> (14<=i<18)%nat -> flag st (id (hit i))=true -> busy st i=true.
Proof.
 intros H I X. destruct (verify _ I) as (_&_&_&_&_&_&F&_&_&A&B&C&D&_).
 pose proof (proj1 (high _ _ H _ _ _ A (width_of _ _ _ C) B X)) as T.
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ C
   (tap7 _ _ _ _ H I F) (tap_bit _ _ H _ _ _ D))) in T. exact (proj1 (andb_prop _ _ T)).
Qed.
Lemma park d st i:observed d st -> (14<=i<18)%nat ->
 flag st (id (parked (row i)))=true -> waiting st i=true.
Proof.
 intros H I X. destruct (verify _ I) as (_&_&_&_&_&_&_&_&F&_&_&_&_&A&B).
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ A
   (tap_bit _ _ H _ _ _ B) (tap7 _ _ _ _ H I F))) in X. exact (proj2 (andb_prop _ _ X)).
Qed.
End PipelineWriteAgain.
