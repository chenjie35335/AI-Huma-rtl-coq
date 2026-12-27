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

From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqDataIssue
 HumaDutStqFastTypeQBStdNormal HumaDutStqStaFields HumaDutStqDataIssue HumaDutStqFastCombined.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutStqFastTypeQBPayloadRoutes .
From Huma Require Import HumaDutStqFastTypeQBPayloadControl.

From Huma Require Import HumaDutStqFastTypeQBStdNormal.

From Huma Require Import HumaDutStqDataIssue HumaDutStqFastTypeQBStdNormal.

From Huma Require Import HumaDutStqFastTypeQBPayloadRoutes.

From Huma Require Import HumaDutStqFastTypeQBSingleFinal HumaDutStqFastTypeQBPayloadRoutes
 HumaDutStqFastCombined HumaDutStqDataResolve HumaDutMemStep HumaDutStqDataIssue HumaDutStqUpdate.
From Huma Require Import HumaDutStqFastTypeQBUnited.
From Huma Require Import HumaDutStqFastTypeQBFReplay HumaDutStqFastTypeQBDFinal HumaDutStqStaOrigin.

From Huma Require Import HumaDutStqFastTypeQBFPacket HumaDutStqFastTypeQBHeldReplay
 HumaDutStqFastTypeQBHeldControl HumaDutStqStaWitness HumaDutStqStaOrigin HumaDutStqDataVersion
 HumaDutStqDataResolve HumaDutMemStep.
Module StqFastTypeQBHeldPacket.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqFastTypeQBFPacket.
Local Opaque StqUpdate.port_at StqUpdate.all StqStaReplay.winner StqDataIssue.selected_port.
Definition packet env s j i x :=
 let q:=qid s j i in let w:=StqProtocol.bits (LoadHistory.key x) in
 StqStaOrigin.address_ok env s j q /\ StqStaWitness.width_path env s j q x /\
 (StqFastCombined.writer env s j q w (StqDataVersion.rs2 (fst(s j)) j i x) \/
  StqDataResolve.agrees env s j q w (MemStep.operand (fst(s(S j))) i x)).
Lemma original env s j i x : StqFastTypeQBPayloadControl.packet env s j i x -> packet env s j i x.
Proof. intros [A [W D]]. exact (conj A (conj W (or_introl D))). Qed.
Definition inputs env s j i x:=
 (response_ok env s j i /\ StqFastTypeQBHeldReplay.data env s j i x) \/ StqFastTypeQBDFinal.inputs env s j i x.
Lemma prior env s j i x : StqFastTypeQBFPacket.inputs env s j i x -> inputs env s j i x.
Proof. intros [[R Y]|P];[left; exact (conj R (or_intror Y))|now right]. Qed.
Theorem reduce start env s j i x :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst(s j)) i ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 LdEnable.trap (fst(s j))=false ->
 StqProtocol.stores (LoadHistory.key (MatchReplay.dispatched s j i))=true ->
 (i<8)%nat -> MatchReplay.dispatched s j i=x ->
 inputs env s j i x -> packet env s j i x.
Proof.
 intros L E N F T S0 I D [[A [V|V]]|Y].
 2:{ apply original. exact (StqFastTypeQBFPacket.reduce _ _ _ _ _ _ L E N F T S0 I D (or_introl (conj A V))). }
 2:{ apply original. exact (StqFastTypeQBDFinal.reduce _ _ _ _ _ _ L E N F T S0 I D Y). }
 pose proof (DutEdge.previous _ _ _ _ L) as O.
 split;[exact (address _ _ _ _ _ L E N F T S0 A)|].
 split;[rewrite <-D;exact (StqFastTypeQBSingleFinal.width _ _ _ _ _ L E N F T S0)|].
 destruct (lifetime _ _ _ _ _ L E N F T S0) as (a&b&B).
 pose proof (StqFastTypeQBFReplay.present _ _ _ _ _ _ _ L E N F T B) as P.
 destruct (StqFastTypeQBPayloadRoutes.history _ _ _ P) as (m&p&W).
 destruct (StqFastTypeQBStdNormal.matched_issue _ _ _ _ _ _ _ _ _ O N B W) as (R&U&_&Y&Z).

 right. rewrite (StqDataVersion.operand _ _ _ _ _ _ L (proj1 (proj2 E)) I).
 assert (H:0<=StqProtocol.bits (LoadHistory.key x)).
 { unfold StqProtocol.bits. repeat destruct (_ =? _);lia. }
 refine (StqFastTypeQBHeldReplay.write _ _ _ _ _ _ _ _ _ _ _ O B W Z _).
 destruct V as [V|V];[|exact (V _ _ _ _ _ B W H)].
 exact (StqFastTypeQBHeldControl.issued _ _ _ _ _ _ _ _ _ _ _ O E I N F B D V W H).
Qed.
End StqFastTypeQBHeldPacket.
