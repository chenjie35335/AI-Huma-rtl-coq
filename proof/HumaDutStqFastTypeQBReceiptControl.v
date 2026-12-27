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
From Huma Require Import HumaDutStqFastTypeQBPayloadRoutes.
From Huma Require Import HumaDutStqFastTypeQBPayloadControl.

From Huma Require Import HumaDutStqFastTypeQBPayloadFinal.
From Huma Require Import HumaDutStqFastTypeQBStdControl HumaDutStqFastTypeQBPayloadFault.
From Huma Require Import HumaDutStqFastTypeQBSuccess.
From Huma Require Import HumaDutStqFastTypeQBDelivered.
From Huma Require Import HumaDutStqFastTypeQBUnited.
Module StqFastTypeQBReceiptControl.

Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqFastTypeQBPayloadRoutes
 StqFastTypeQBDelivered StqFastTypeQBPayloadFault StqFastTypeQBPayloadFinal.
Local Opaque StqUpdate.port_at StqUpdate.all StqStaReplay.winner StqDataIssue.selected_port.
Definition routed env s j i :=
 fault (fst (s j)) (qid s j i)=false /\
 forall a b,span env s j i a b -> intact env s j i a /\ sourced env s j i a.
Theorem exact_status start env s j i :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 LdEnable.trap (fst (s j))=false ->
 StqProtocol.stores (LoadHistory.key (MatchReplay.dispatched s j i))=true ->
 routed env s j i <-> status s j i.
Proof.
 intros L E N F T S0. pose proof (DutEdge.previous _ _ _ _ L) as O. split.
 - intros [Y M]. destruct (lifetime _ _ _ _ _ L E N F T S0) as (a&b&B).
   destruct (StqFastTypeQBSuccess.noticed _ _ _ _ _ _ _ L E N F T S0 B Y) as (k&r&v&R&X&H&_).
   destruct (history (response env s j i) a j ltac:(exists r,v;split;[lia|exact H])) as (m&w&W).
   destruct (M a b B) as [K D].
   destruct (kept _ _ _ _ _ _ _ _ _ O B W K) as [P U].
   exact (conj (proj2 U (D m w W)) (conj P Y)).
 - intros [V [P Y]]. split;[exact Y|]. intros a b B.
   pose proof (guarded _ _ _ _ _ _ _ O B P) as K. split;[exact K|].
   intros m w W. exact (proj1 (proj2 (kept _ _ _ _ _ _ _ _ _ O B W K)) V).
Qed.
Definition inputs env s j i x :=
 routed env s j i /\ forall a b,span env s j i a b ->
 address_input env s j i a x /\ StqFastTypeQBStdControl.producer env s j i a x.
Theorem reduce start env s j i x :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 LdEnable.trap (fst (s j))=false ->
 StqProtocol.stores (LoadHistory.key (MatchReplay.dispatched s j i))=true ->
 inputs env s j i x -> StqFastTypeQBPayloadControl.packet env s j i x.
Proof.
 intros L E N F T S0 [U D].
 exact (StqFastTypeQBStdControl.reduce _ _ _ _ _ x L E N F T S0
   (conj (proj1 (exact_status _ _ _ _ _ L E N F T S0) U) D)).
Qed.
End StqFastTypeQBReceiptControl.
