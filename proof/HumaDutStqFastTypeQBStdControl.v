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

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdEnable.

From Huma Require Import HumaDutStqFastTypeQBBirth .
From Huma Require Import HumaDutStqFastTypeQBTrace .
From Huma Require Import HumaDutStqFastTypeQBOrder .
From Huma Require Import HumaDutStqFastTypeQBSequence .

From Huma Require Import HumaDutStqFastTypeQBKeep .

From Huma Require Import HumaDutStqFastTypeQBGrantAt .

From Huma Require Import HumaDutStqFastTypeQBCpStable .

From Huma Require Import HumaDutNpcDeepJalFront.

From Huma Require Import HumaDutStqFastTypeQBPaidPending .
From Huma Require Import HumaDutStqFastTypeQBPaidDeferred .

From Huma Require Import HumaDutStqFastTypeQBRestoreOwner .

From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqDataIssue HumaDutStqFastMixed.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge HumaDutStqProtocol HumaDutStqDataVersion
 HumaDutLoadHistory.
From Huma Require Import HumaDutStqFastTypeQBPayloadRoutes .
From Huma Require Import HumaDutStqFastTypeQBPayloadControl.
From Huma Require Import HumaDutStqFastTypeQBPayloadStd.
From Huma Require Import HumaDutStqFastTypeQBStdNormal HumaDutStqFastTypeQBPayloadFinal.
From Huma Require Import HumaDutStqFastTypeQBUnited.
Module StqFastTypeQBStdControl.

Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqFastTypeQBPayloadFinal StqFastTypeQBPayloadStd.
Local Opaque StqFastMixed.coherent StqDataIssue.selected_port.
Definition producer env s j i a x :=
 forall k p,last (std s j i) a j k p -> StqDataIssue.supported p ->
 send_at env s k p -> identity s j i k p ->
 StqFastMixed.coherent s k p (StqProtocol.bits (LoadHistory.key x)) (StqDataVersion.rs2 (fst (s j)) j i x).
Definition inputs env s j i x :=
 status s j i /\ forall a b,span env s j i a b ->
 address_input env s j i a x /\ producer env s j i a x.
Theorem transfer start env s j i x :
 DutTrace.legal start env s j -> StqFastTypeQPlain.no_atomic s j ->
 inputs env s j i x -> StqFastTypeQBPayloadFinal.inputs env s j i x.
Proof.
 intros L N [Y H]. split;[exact Y|].
 intros a b B. destruct (H a b B) as [A D]. split;[exact A|].
 intros k p W I G _.
 destruct (StqFastTypeQBStdNormal.matched_issue _ _ _ _ _ _ _ _ _ L N B W) as (_&_&_&T&R).
 exact (conj R (D k p W I G T)).
Qed.
Theorem reduce start env s j i x :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 LdEnable.trap (fst (s j))=false ->
 StqProtocol.stores (LoadHistory.key (MatchReplay.dispatched s j i))=true ->
 inputs env s j i x -> StqFastTypeQBPayloadControl.packet env s j i x.
Proof.
 intros L E N F T S0 U.
 exact (StqFastTypeQBPayloadFinal.reduce _ _ _ _ _ x L E N F T S0
    (transfer _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) N U)).
Qed.
End StqFastTypeQBStdControl.
