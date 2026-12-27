From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus.
From Huma Require Import HumaDutExMulCapture.

Import ExMulCapture.

From Huma Require Import HumaDutPipelineWriteBits.
Import PipelineWriteBits.
From Huma Require Import HumaDutPipelineWriteValid.
Import PipelineWriteValid.

From Huma Require Import HumaDutPipelineWriteFeedback.
Import PipelineWriteFeedback.

From Huma Require Import HumaDutCauseGate.
Module PipelineWritePark.
Import CauseMux.
Definition issued:=pack7 (L 177664 156 764) (L 177648 521 252) (L 177632 521 246)
  (L 177617 812 374) (L 177602 804 400) (L 177586 804 388) (L 177573 804 367).
Definition invPin:=L 177999 812 692.
Lemma cert:ArbBus.valid issued /\ drives invPin 7 (VExprUniOp VUniNeg (RV.resize 7 (ArbBus.expr issued))).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma check i:(14<=i<18)%nat ->
 ArbBus.field issued (Z.of_nat i-14) 1=Some (Some (direct (useNew (wires i)) 1)).
Proof.
 intro I. assert (A:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
 destruct A as [->|[->|[->| ->]]];vm_compute;repeat constructor;discriminate.
Qed.
Lemma clip7 x : clip 7 x=x mod 2^7.
Proof.
 unfold clip,sized,szBAnd,szNorm,szNormZ. cbn [szof snof zof].
 rewrite !Z.max_id. cbn [zof szof snof].
 rewrite ?Z.mod_mod,(Z.mod_small (2^7-1) (2^7)) by lia.
 replace (2^7-1) with (Z.ones 7) by reflexivity.
 rewrite Z.land_ones,!Z.mod_mod by lia. reflexivity.
Qed.
Lemma inv x i : 0<=i<7 -> Z.testbit (neg 7 x) i=negb (Z.testbit x i).
Proof.
 intro I. unfold neg. rewrite !clip7.
 replace (2^7-1-x mod 2^7) with (Z.lnot (x mod 2^7)+1*2^7) by (unfold Z.lnot;lia).
 rewrite Z.mod_add by lia. rewrite Z.mod_pow2_bits_low,Z.lnot_spec,Z.mod_pow2_bits_low by lia. reflexivity.
Qed.
Lemma inv7 d st l e x:observed d st -> drives l 7 (VExprUniOp VUniNeg (RV.resize 7 e)) ->
 ev d st e=value 7 x -> rd d st (id l)=value 7 (neg 7 x).
Proof.
 intros H B P. apply (compute _ _ H _ _ _ _ _ _ B). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
 unfold ev in P. rewrite P. reflexivity.
Qed.
Lemma cancel d st i:observed d st -> (14<=i<18)%nat ->
 flag st (id (useNew (wires i)))=true -> start st i=false.
Proof.
 intros H I F. destruct cert as [A B].
 destruct PipelineWriteValid.layout as (_&_&R&_&D&E&_).
 destruct (ArbBus.evaluate _ _ _ H A) as [V P].
 change (ev d st (ArbBus.expr issued)=value 7 (ArbBus.val st issued)) in P.
 pose proof (inv7 _ _ _ _ _ H B P) as C.
 assert (Z:0<=neg 7 (ArbBus.val st issued)<2^7) by (unfold neg;rewrite clip7;apply Z.mod_pos_bound;lia).
 unfold start,nthBit. rewrite (drive d st rise _ (op invPin) true _ _ H (ArbBus.evaluate _ _ _ H R)
   (conj Z C) D),Z.land_spec,inv by lia.
 rewrite (out _ _ _ _ _ H I A eq_refl (check _ I)),F. apply andb_false_r.
Qed.
End PipelineWritePark.
