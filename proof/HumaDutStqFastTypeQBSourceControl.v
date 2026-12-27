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

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdEnable.

From Huma Require Import HumaDutNpcDeepJalFront.

From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqStaFields HumaDutStqDataIssue.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge HumaDutStqProtocol HumaDutLoadHistory.

From Huma Require Import HumaDutStqFastTypeQBPayloadControl.

From Huma Require Import HumaDutStqFastTypeQBPayloadFinal.
From Huma Require Import HumaDutStqFastTypeQBStdControl HumaDutStqFastTypeQBPayloadFault.

From Huma Require Import HumaDutStqFastTypeQBDelivered.
From Huma Require Import HumaDutStqFastTypeQBReceiptControl.

From Huma Require Import HumaDutStqFastTypeQBSource.
From Huma Require Import HumaDutStqFastTypeQBUnited.
Module StqFastTypeQBSourceControl.

Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqFastTypeQBDelivered StqFastTypeQBPayloadFault
 StqFastTypeQBPayloadFinal.
Local Opaque StqUpdate.port_at StqUpdate.all StqStaReplay.winner StqDataIssue.selected_port.
Definition retained env s j i :=
 forall a b,span env s j i a b -> intact env s j i a.
Definition inputs env s j i x :=
 fault (fst (s j)) (qid s j i)=false /\
 (physical (fst (s j)) (qid s j i)=true \/ retained env s j i) /\
 forall a b,span env s j i a b ->
 address_input env s j i a x /\ StqFastTypeQBStdControl.producer env s j i a x.
Theorem status start env s j i :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 LdEnable.trap (fst (s j))=false ->
 StqProtocol.stores (LoadHistory.key (MatchReplay.dispatched s j i))=true ->
 fault (fst (s j)) (qid s j i)=false ->
 (physical (fst (s j)) (qid s j i)=true \/ retained env s j i) ->
 StqFastTypeQBPayloadFinal.status s j i.
Proof.
 intros L E N F T S0 Y K. pose proof (DutEdge.previous _ _ _ _ L) as O.
 apply (proj1 (StqFastTypeQBReceiptControl.exact_status _ _ _ _ _ L E N F T S0)).
 split;[exact Y|]. intros a b B.
 split;[|exact (StqFastTypeQBSource.covered _ _ _ _ _ _ _ O B)].
 destruct K as [P|K];[exact (guarded _ _ _ _ _ _ _ O B P)|exact (K a b B)].
Qed.
Theorem reduce start env s j i x :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 LdEnable.trap (fst (s j))=false ->
 StqProtocol.stores (LoadHistory.key (MatchReplay.dispatched s j i))=true ->
 inputs env s j i x -> StqFastTypeQBPayloadControl.packet env s j i x.
Proof.
 intros L E N F T S0 [Y [K D]].
 exact (StqFastTypeQBStdControl.reduce _ _ _ _ _ x L E N F T S0
   (conj (status _ _ _ _ _ L E N F T S0 Y K) D)).
Qed.
End StqFastTypeQBSourceControl.
