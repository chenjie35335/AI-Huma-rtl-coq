From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutWbRobRetained.
Import WbRobRetained.

From Huma Require Import HumaDutPipelineFillView.
Import PipelineFillView.
From Huma Require Import HumaDutPipelineFillQueue.
Import PipelineFillQueue.

From Huma Require Import HumaDutPipelineFillAxi HumaDutPipelineFillRun.
From Huma Require Import HumaDutPipelineFillLlc.
Module PipelineFillDelay.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j k:nat).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis W:forall t,(k<=t<=j)%nat -> held (fst(s t)).
Lemma power t:(k<=t<j)%nat -> MatchDecodeBus.powered (env t)=true.
Proof.
 intro X. exact (PipelineFillRun.powered _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia)) (proj1 (W (S t) ltac:(lia)))).
Qed.
Lemma wb t:(k<t<=j)%nat -> response (fst(s t))=false.
Proof.
 intro T. destruct (PipelineFillRun.continuous _ _ _ _ _ L W t T) as (_&_&_&_&R&_). exact R.
Qed.
Lemma fifo t:(k<=t<j)%nat -> PipelineFillAxi.size (fst(s t))=0.
Proof.
 intro T. exact (PipelineFillAxi.empty _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))
   (power t T) (wb (S t) ltac:(lia))).
Qed.
Lemma llc t:(k<t /\ t+2<=j)%nat -> PipelineFillAxi.incoming (fst(s t))=false.
Proof.
 intro T. exact (PipelineFillAxi.quiet _ _ _ _ (prefix _ _ _ _ (S(S t)) L ltac:(lia))
    (power t ltac:(lia)) (power (S t) ltac:(lia)) (wb t ltac:(lia)) (wb (S t) ltac:(lia)) (wb (S(S t)) ltac:(lia))).
Qed.
Lemma silent t:(k<=t /\ t+3<=j)%nat -> PipelineFillLlc.silent (fst(s t)).
Proof.
 intro T. exact (PipelineFillLlc.quiet _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))
    (power t ltac:(lia)) (llc (S t) ltac:(lia))).
Qed.
End Run.
Corollary seven init env s k:DutTrace.legal init env s (k+6)%nat ->
 (forall t,(k<=t<=k+6)%nat -> held (fst(s t))) ->
 forall n,(0<=n<=3)%nat ->
 PipelineFillLlc.silent (fst(s(k+n)%nat)) /\ PipelineFillAxi.incoming (fst(s(S(k+n))))=false.
Proof.
 intros L W n N. exact (conj (silent _ _ _ _ _ L W (k+n)%nat ltac:(lia))
  (llc _ _ _ _ _ L W (S(k+n)) ltac:(lia))).
Qed.
End PipelineFillDelay.
