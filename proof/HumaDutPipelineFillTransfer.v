From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus HumaDutInput.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

Import Bus.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutWbRobRetained.
Import WbRobRetained.

From Huma Require Import HumaDutPipelineFillView.
Import PipelineFillView.

From Huma Require Import HumaDutPipelineFillDelay HumaDutPipelineFillSend.
Import PipelineFillSend.

From Huma Require Import HumaDutPipelineFillPending.
Import PipelineFillPending.

From Huma Require Import HumaDutPipelineFillFlow.
Import PipelineFillFlow.

From Huma Require Import HumaDutPipelineFillPost.
Import PipelineFillPost.

From Huma Require Import HumaDutPipelineFillPre.
Module PipelineFillTransfer.
Theorem depart init env s j:
 DutTrace.legal init env s (S j) -> MatchDecodeBus.powered (env j)=true ->
 occupied (fst(s j))=true -> occupied (fst(s(S j)))=false -> active (fst(s(S j))).
Proof.
 intros L P U V. apply (clocked _ _ _ _ L P).
 destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [A K]]].
 destruct (stolen (fst(s j))) eqn:X;[exact (PipelineFillPre.launch _ _ H X)|].
 apply (PipelineFillPost.launch _ _ H).
 - intros f p n W. unfold input_at in W.
   destruct (row_at inputs p n) as [[z w b a e]|] eqn:E; [|contradiction].
   destruct a; [contradiction|]. change (z=f) in W. subst f.
   destruct (K _ _ _ E) as [u [_ B]]. eexists. exact (eq_trans (A _ _ _ E) B).
 - rewrite (moved _ _ _ _ L P),U,X in V.
   destruct (selected (fst(s j)));[reflexivity|].
   destruct (ack (fst(s(S j))));discriminate V.
Qed.
Theorem progress init env s j k t u:
 DutTrace.legal init env s j -> (forall x,(k<=x<=j)%nat -> held (fst(s x))) ->
 (k<t<=u /\ u<=j)%nat -> ack (fst(s t))=true ->
 occupied (fst(s u))=true \/ exists y,(t<y<=u)%nat /\ active (fst(s y)).
Proof.
 intros L W. induction u as [|u IH];[lia|]. intros T A.
 pose proof (prefix _ _ _ _ (S u) L ltac:(lia)) as E.
 pose proof (PipelineFillDelay.power _ _ _ _ _ L W u ltac:(lia)) as P.
 destruct (Nat.eq_dec t (S u)) as [->|D];[left;rewrite (moved _ _ _ _ E P),A;reflexivity|].
 destruct (IH ltac:(lia) A) as [B|[y [C V]]];[|right;exists y;split;[lia|assumption]].
 destruct (occupied (fst(s(S u)))) eqn:F;[left;reflexivity|].
 right;exists (S u);split;[lia|exact (depart _ _ _ _ E P B F)].
Qed.
End PipelineFillTransfer.
