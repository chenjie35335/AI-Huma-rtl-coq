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

From Huma Require Import HumaDutMatchReplay HumaDutStqProtocol HumaDutLoadHistory.

From Huma Require Import HumaDutStqUpdate.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdEnable.

From Huma Require Import HumaStore.

From Huma Require Import HumaDutNpcDeepJalFront.
From Huma Require Import HumaDutRobDonePhysical.

From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqStaStage HumaDutStqStaFields
 HumaDutStqDataIssue HumaDutStqStaHistory HumaDutStqStaWitness.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutStqFastTypeQBPayloadRoutes.
From Huma Require Import HumaDutStqFastTypeQBPayloadControl.

From Huma Require Import HumaDutStqFastTypeQBPayloadFinal.
From Huma Require Import HumaDutStqFastTypeQBStdControl HumaDutStqFastTypeQBPayloadFault
 HumaDutStqFastTypeQBPayloadNotify.

From Huma Require Import HumaDutStqStaHistory.

From Huma Require Import HumaDutStqFastTypeQBWidthValue.
From Huma Require Import HumaDutStqFastTypeQBWidthLatest.
From Huma Require Import HumaDutStqFastTypeQBSingleUnique.
From Huma Require Import HumaDutStqFastTypeQBSingleControl.

From Huma Require Import HumaDutStqFastTypeQBSingleRoute.

From Huma Require Import HumaDutStqFastTypeQBPayloadNotify HumaDutStqFastTypeQBSingleEarly.
From Huma Require Import HumaDutStqFastTypeQBSingleControl HumaDutStqFastTypeQBSingleUnique.
From Huma Require Import HumaDutStqFastTypeQBSingleClosed HumaDutStqFastTypeQBSingleRoute HumaDutStqFastTypeQBSingleControl HumaDutStqFastTypeQBSingleUnique HumaDutStqFastTypeQBPayloadNotify HumaDutStqFastTypeQBSingleEarly HumaDutStqFastTypeQBPayloadRoutes HumaDutStqFastTypeQBWidthValue HumaDutStqFastTypeQBWidthLatest.
From Huma Require Import HumaDutStqFastTypeQBUnited.
Module StqFastTypeQBSingleFinal.

Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqFastTypeQBPayloadFault StqFastTypeQBPayloadFinal.
Local Opaque StqUpdate.port_at StqUpdate.all StqStaReplay.winner StqDataIssue.selected_port.
Definition sources env s j i x :=
 fault (fst (s j)) (qid s j i)=false /\
 forall a b,span env s j i a b ->
 (forall m p,last (sta env s j i) a j m p -> StqStaStage.member_port p ->
 trigger env s m p -> links s j i m p -> resolved env s j i m) /\ StqFastTypeQBStdControl.producer env s j i a x.

Definition inputs env s j i x := sources env s j i x \/ StqFastTypeQBSingleRoute.inputs env s j i x.
Theorem transfer start env s j i x :
 DutTrace.legal start env s j -> StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 inputs env s j i x -> StqFastTypeQBSingleControl.inputs env s j i x.
Proof.
 intros L N F [[Y G]|U];[|exact (StqFastTypeQBSingleRoute.transfer _ _ _ _ _ _ L U)].
 exact (StqFastTypeQBSingleControl.from_sources _ _ _ _ _ (conj Y (conj (StqFastTypeQBSingleClosed.history _ _ _ _ L N F i) G))).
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
 exact (StqFastTypeQBSingleControl.reduce _ _ _ _ _ x L E N F T S0 I D
   (transfer _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) N F U)).
Qed.

Theorem width start env s j i :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 LdEnable.trap (fst (s j))=false ->
 StqProtocol.stores (LoadHistory.key (MatchReplay.dispatched s j i))=true ->
 StqStaWitness.width_path env s j (qid s j i) (MatchReplay.dispatched s j i).
Proof.
 intros L E N F T S0. pose proof (DutEdge.previous _ _ _ _ L) as O.
 destruct (lifetime _ _ _ _ _ L E N F T S0) as (a&b&B).
 destruct (StqFastTypeQBPayloadNotify.notified _ _ _ _ _ _ _ L E N F T S0 B) as (u&U&H).
 destruct (StqFastTypeQBSingleEarly.before _ _ _ _ _ _ _ _ O B U H) as (r&p&R&W).
 pose proof (StqFastTypeQBSingleClosed.history _ _ _ _ O N F i a b B) as Fresh.
 pose proof (StqFastTypeQBSingleUnique.single _ _ _ _ _ _ _ _ _ O N B Fresh R W) as A.
 destruct r as [|r];[lia|].
 assert (M:(a<=r /\ S r<j)%nat) by lia.
 destruct (address_hit _ _ _ _ _ _ _ r p O B M W) as (P&V&Z).
 pose proof (StqFastTypeQBWidthLatest.linked _ _ _ _ _ _ r p O ltac:(lia) P Z (Fresh r p M W P V Z)) as Y.
 pose proof (proj1 (RobPhysical.event _ _ _ _ _ L E)) as I.
 exact (StqFastTypeQBPayloadRoutes.width _ _ _ _ _ _ _ r p _ O B (conj M (conj W A))
  (StqFastTypeQBWidthValue.size _ _ _ _ _ _ _ r p O N I B ltac:(lia) P V Y)).
Qed.
Theorem size start env s j i :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 LdEnable.trap (fst (s j))=false ->
 StqProtocol.stores (LoadHistory.key (MatchReplay.dispatched s j i))=true ->
 HumaStore.width (StqStaHistory.func env s j (qid s j i)) =
 StqProtocol.bits (LoadHistory.key (MatchReplay.dispatched s j i)).
Proof.
 intros L E N F T S0. exact (StqStaWitness.size_ok _ _ _ _ _ S0 (width _ _ _ _ _ L E N F T S0)).
Qed.
End StqFastTypeQBSingleFinal.
