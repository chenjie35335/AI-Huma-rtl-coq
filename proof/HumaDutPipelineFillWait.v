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
From Huma Require Import HumaDutEdge.
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutWbRobRetained.
Import WbRobRetained.

From Huma Require Import HumaDutPipelineFillView.
Import PipelineFillView.

From Huma Require Import HumaDutPipelineFillDelay HumaDutPipelineFillSend.
Import PipelineFillSend.

From Huma Require Import HumaDutPipelineFillAck.
Import PipelineFillAck.
Module PipelineFillWait.
Lemma takes init env s t:DutTrace.legal init env s (S(S t)) ->
 MatchDecodeBus.powered (env t)=true ->
 MatchDecodeBus.powered (env (S t))=true ->
 usable (fst(s t))=true -> usable (fst(s(S t)))=true ->
 ack (fst(s(S t)))=true \/ ack (fst(s(S(S t))))=true.
Proof.
 intros L P Q U V.
 destruct (accepted _ _ _ _ (DutEdge.previous _ _ _ _ L) P) as [A B].
 pose proof (proj1 (accepted _ _ _ _ L Q)) as C.
 rewrite A,C,B,U,V. destruct (prepared (fst(s t)));[left|right];reflexivity.
Qed.
Theorem waiting init env s j k t:DutTrace.legal init env s j ->
 (forall u,(k<=u<=j)%nat -> held (fst(s u))) ->
 (k<=t /\ t+2<j)%nat ->
 request (fst(s(S(S t))))=true ->
 flag (fst(s t)) 194413=true \/ flag (fst(s(S t))) 194413=true.
Proof.
 intros L W T R.
 destruct (flag (fst(s t)) 194413) eqn:X;[left;reflexivity|].
 destruct (flag (fst(s(S t))) 194413) eqn:Y;[right;reflexivity|].
 pose proof (persistent _ _ _ _ _ L W t (S(S t)) ltac:(lia) R) as Rt.
 pose proof (persistent _ _ _ _ _ L W (S t) (S(S t)) ltac:(lia) R) as Ru.
 assert (E:usable (fst(s t))=true) by (unfold usable;rewrite Rt,X;reflexivity).
 assert (F:usable (fst(s(S t)))=true) by (unfold usable;rewrite Ru,Y;reflexivity).
 destruct (takes _ _ _ t (prefix _ _ _ _ (S(S t)) L ltac:(lia))
  (PipelineFillDelay.power _ _ _ _ _ L W t ltac:(lia))
  (PipelineFillDelay.power _ _ _ _ _ L W (S t) ltac:(lia)) E F) as [A|A].
 - rewrite (accepted_wait _ _ _ _ _ L W (S t) (S(S t)) ltac:(lia) A) in R. discriminate R.
 - rewrite (accepted_wait _ _ _ _ _ L W (S(S t)) (S(S t)) ltac:(lia) A) in R. discriminate R.
Qed.
End PipelineFillWait.
