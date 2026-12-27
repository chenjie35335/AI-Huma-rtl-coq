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

From Huma Require Import HumaDutPipelineFillTransfer.

From Huma Require Import HumaDutPipelineFillStay.
Import PipelineFillStay.
From Huma Require Import HumaDutPipelineFillPort.
Import PipelineFillPort.
Module PipelineFillTransit.
Lemma keep init env s k:DutTrace.legal init env s (S k) ->
 MatchDecodeBus.powered (env k)=true ->
 active (fst(s k)) -> go (fst(s k))=false -> active (fst(s(S k))).
Proof.
 intros L R A F. apply (persist _ _ _ _ L R A).
 destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [B K]]].
 rewrite (PipelineFillPort.accepted _ _ H);[assumption| |assumption].
 intros f p n W. unfold input_at in W.
 destruct (row_at inputs p n) as [[z w b a e]|] eqn:E; [|contradiction].
 destruct a; [contradiction|]. change (z=f) in W. subst f.
 destruct (K _ _ _ E) as [u [_ V]]. eexists. exact (eq_trans (B _ _ _ E) V).
Qed.
Definition reached (s:nat->IFF) t u:=
 occupied (fst(s u))=true \/ ((t<u)%nat /\ active (fst(s u))) \/
 exists y,(t<y<u)%nat /\ active (fst(s y)) /\ go (fst(s y))=true.
Theorem progress init env s j k t u:
 DutTrace.legal init env s j -> (forall x,(k<=x<=j)%nat -> held (fst(s x))) ->
 (k<t<=u /\ u<=j)%nat -> ack (fst(s t))=true -> reached s t u.
Proof.
 intros L W. induction u as [|u IH];[lia|]. intros T A.
 pose proof (prefix _ _ _ _ (S u) L ltac:(lia)) as E.
 pose proof (PipelineFillDelay.power _ _ _ _ _ L W u ltac:(lia)) as P.
 destruct (Nat.eq_dec t (S u)) as [->|D];[left;rewrite (moved _ _ _ _ E P),A;reflexivity|].
 destruct (IH ltac:(lia) A) as [B|[[Older C]|[y [Y Z]]]].
 - destruct (occupied (fst(s(S u)))) eqn:F;[left;exact F|].
   right;left;split;[lia|];exact (PipelineFillTransfer.depart _ _ _ _ E P B F).
 - destruct (go (fst(s u))) eqn:F.
   + right;right;exists u;split;[lia|exact (conj C F)].
   + right;left;split;[lia|];exact (keep _ _ _ _ E P C F).
 - right;right;exists y;split;[lia|assumption].
Qed.
End PipelineFillTransit.
