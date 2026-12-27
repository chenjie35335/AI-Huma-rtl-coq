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

From Huma Require Import HumaDutRobDonePhysical.
From Huma Require Import HumaDutPriority.
From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutMatchReplay HumaDutStqProtocol HumaDutLoadHistory.

From Huma Require Import HumaDutStqUpdate.
Import StqWrite.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdEnable.

From Huma Require Import HumaDutNpcDeepJalFront.
From Huma Require Import HumaDutRobDonePhysical.

From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqDataIssue
 HumaDutStqFastTypeQBStdNormal HumaDutStqStaFields HumaDutStqDataHistory HumaDutStqDataIssue
 HumaDutStqFastCombined.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutStqFastTypeQBPayloadRoutes .
From Huma Require Import HumaDutStqFastTypeQBPayloadControl.

From Huma Require Import HumaDutStqFastTypeQBStdNormal HumaDutStqFastTypeQBPayloadFinal.
From Huma Require Import HumaDutStqFastTypeQBStdControl HumaDutStqFastTypeQBPayloadFault
 HumaDutStqFastTypeQBPayloadReady.

From Huma Require Import HumaDutStqDataIssue HumaDutStqFastTypeQBStdNormal.

From Huma Require Import HumaDutStqFastTypeQBPayloadReady.
From Huma Require Import HumaDutStqFastTypeQBPayloadRoutes.

From Huma Require Import HumaDutStqFastTypeQBDClosed.
From Huma Require Import HumaDutStqFastTypeQBStdControl.
From Huma Require Import HumaDutStqFastTypeQBDProducer HumaDutStqFastTypeQBSingleFinal
 HumaDutStqFastTypeQBStdControl HumaDutStqFastTypeQBPayloadRoutes HumaDutStqFastCombined
 HumaDutStqDataResolve HumaDutStqDataHistory HumaDutMemStep HumaDutStqDataIssue HumaDutStqHistory
 HumaDutStqUpdate HumaDutStqStaStage HumaDutStqWrite.
From Huma Require Import HumaDutStqFastTypeQBUnited.
From Huma Require Import HumaDutStqFastTypeQBFReplay HumaDutStqFastTypeQBFResponse HumaDutStqFastTypeQBDFinal HumaDutStqFastTypeQBPayloadSeen HumaDutStqStaOrigin.
Module StqFastTypeQBFPacket.

Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqFastTypeQBPayloadFault StqFastTypeQBPayloadFinal
 StqFastTypeQBDProducer StqFastTypeQBDClosed.
Local Opaque StqUpdate.port_at StqUpdate.all StqStaReplay.winner StqDataIssue.selected_port.

Definition response_ok env s j i :=
 forall a b,span env s j i a b ->
 forall m p,last (sta env s j i) a j m p -> StqStaStage.member_port p ->
 trigger env s m p -> links s j i m p -> resolved env s j i m.
Theorem address start env s j i :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst(s j)) i ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 LdEnable.trap (fst(s j))=false ->
 StqProtocol.stores (LoadHistory.key (MatchReplay.dispatched s j i))=true ->
 response_ok env s j i -> StqStaOrigin.address_ok env s j (qid s j i).
Proof.
 intros L E R U T S0 A. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (lifetime _ _ _ _ _ L E R U T S0) as (a&b&V).
 destruct (StqFastTypeQBFResponse.status _ _ _ _ _ L E R U T S0) as [W Phys].
 pose proof (proj1 (proj1 (StqFastTypeQBPayloadSeen.reached _ _ _ _ _ _ _ P V)) W) as Present.
 destruct (StqFastTypeQBPayloadRoutes.history _ _ _ Present) as (k&p&J).
 destruct (address_hit _ _ _ _ _ _ _ _ _ P V (proj1 J) (proj1 (proj2 J))) as (O&Tr&Link).
 destruct (StqFastTypeQBPayloadReady.latest_response _ _ _ _ _ _ _ _ _ P V J Phys) as (r&v&Range&Val&Last).
 pose proof (A a b V k p J O Tr Link r v Range Val Last) as X.
 apply (StqFastTypeQBPayloadRoutes.address _ _ _ _ _ _ _ _ V J).
 exists r. rewrite <- X. auto.
Qed.
Definition inputs env s j i x:=
 (response_ok env s j i /\ StqFastTypeQBFReplay.data env s j i x) \/ StqFastTypeQBDFinal.inputs env s j i x.
Theorem reduce start env s j i x :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst(s j)) i ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 LdEnable.trap (fst(s j))=false ->
 StqProtocol.stores (LoadHistory.key (MatchReplay.dispatched s j i))=true ->
 (i<8)%nat -> MatchReplay.dispatched s j i=x ->
 inputs env s j i x -> StqFastTypeQBPayloadControl.packet env s j i x.
Proof.
 intros L E N F T S0 I D [[A V]|Y];[|exact (StqFastTypeQBDFinal.reduce _ _ _ _ _ _ L E N F T S0 I D Y)].
 pose proof (DutEdge.previous _ _ _ _ L) as O.
 split;[exact (address _ _ _ _ _ L E N F T S0 A)|].
 split;[rewrite <-D;exact (StqFastTypeQBSingleFinal.width _ _ _ _ _ L E N F T S0)|].
 destruct (lifetime _ _ _ _ _ L E N F T S0) as (a&b&B).
 pose proof (StqFastTypeQBFReplay.present _ _ _ _ _ _ _ L E N F T B) as P.
 destruct (StqFastTypeQBPayloadRoutes.history _ _ _ P) as (m&p&W).
 destruct (StqFastTypeQBStdNormal.matched_issue _ _ _ _ _ _ _ _ _ O N B W) as (R&U&_&Y&Z).
 pose proof (StqFastTypeQBFReplay.source _ _ _ _ _ _ O E N F I D V a b B m p W R U Y) as G.
 exact (StqFastTypeQBPayloadRoutes.data _ _ _ _ _ _ _ m p _ _ O B W (conj Z G)).
Qed.
End StqFastTypeQBFPacket.
