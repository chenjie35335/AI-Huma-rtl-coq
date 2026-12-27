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

From Huma Require Import HumaDutPriority.

From Huma Require Import HumaDutMatchReplay HumaDutStqProtocol HumaDutLoadHistory.

From Huma Require Import HumaDutStqUpdate.

From Huma Require Import HumaDutStqFastTypeQLink.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdEnable.

From Huma Require Import HumaDutRobDoneDispatch.

From Huma Require Import HumaDutNpcDeepJalFront.
From Huma Require Import HumaDutStqFastTypeQLink.

From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqStaStage HumaDutStqStaFields
 HumaDutStqDataIssue.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge HumaDutStqProtocol HumaDutLoadHistory.

From Huma Require Import HumaDutStqFastTypeQBPayloadControl.

From Huma Require Import HumaDutStqFastTypeQBPayloadFinal.
From Huma Require Import HumaDutStqFastTypeQBStdControl HumaDutStqFastTypeQBPayloadFault.

From Huma Require Import HumaDutStqFastTypeQBSourceControl HumaDutStqFastTypeQBWidthHistory.

From Huma Require Import HumaDutRobDoneDispatch.
From Huma Require Import HumaDutStqFastTypeQBWidthTags HumaDutStqFastTypeQBWidthControl HumaDutStqFastTypeQBWidthValue.
From Huma Require Import HumaDutStqFastTypeQBUnited.
Module StqFastTypeQBWidthLatest.

Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqFastTypeQBPayloadFault StqFastTypeQBPayloadFinal
 StqFastTypeQBWidthHistory StqFastTypeQBSourceControl.
Local Opaque StqUpdate.port_at StqUpdate.all StqStaReplay.winner StqDataIssue.selected_port.
Definition current env s j i a m p :=
 forall t k,routed env s m p t k ->
 let st:=fst (s (S t)) in
 StqFastTypeQLink.lane st k=qid s j i -> RobDispatch.index st k=rob s j i ->
 (a<=S t)%nat.
Lemma linked start env s j i a m p :
 DutTrace.legal start env s j -> (m<j)%nat -> StqStaStage.member_port p -> links s j i m p ->
 current env s j i a m p -> StqFastTypeQBWidthValue.aligned env s j i a m p.
Proof.
 intros L M P T C t k X. destruct (StqFastTypeQBWidthTags.tags _ _ _ _ _ _ _ _ _ L M P T X) as [A B].
 exact (conj (C t k X A B) A).
Qed.
Definition address env s j i a :=
 forall m p,last (sta env s j i) a j m p -> StqStaStage.member_port p ->
 trigger env s m p -> links s j i m p -> current env s j i a m p /\ resolved env s j i m.
Definition inputs env s j i x :=
 fault (fst (s j)) (qid s j i)=false /\
 (physical (fst (s j)) (qid s j i)=true \/ retained env s j i) /\
 forall a b,span env s j i a b ->
 (address env s j i a \/ address_input env s j i a x) /\ StqFastTypeQBStdControl.producer env s j i a x.
Theorem transfer start env s j i x :
 DutTrace.legal start env s j -> inputs env s j i x -> StqFastTypeQBWidthControl.inputs env s j i x.
Proof.
 intros L [Y [K G]]. split;[exact Y|]. split;[exact K|].
 intros a b B. destruct (G a b B) as [[W|W] R];[|exact (conj (or_intror W) R)].
 split;[|exact R]. left. intros m p M P T Z. destruct (W _ _ M P T Z) as [A F].
 split;[|exact F]. destruct M as [J _].
 exact (linked _ _ _ _ _ _ m p L ltac:(lia) P Z A).
Qed.
Theorem reduce start env s j i x :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 LdEnable.trap (fst (s j))=false ->
 StqProtocol.stores (LoadHistory.key (MatchReplay.dispatched s j i))=true ->
 (i<8)%nat -> MatchReplay.dispatched s j i=x ->
 inputs env s j i x -> StqFastTypeQBPayloadControl.packet env s j i x.
Proof.
 intros L E N F T S0 I D U.
 exact (StqFastTypeQBWidthControl.reduce _ _ _ _ _ x L E N F T S0 I D
   (transfer _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) U)).
Qed.
End StqFastTypeQBWidthLatest.
