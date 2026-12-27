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
From Huma Require Import HumaDutStqFastTypeQBFProducer HumaDutStqFastTypeQBFNotify HumaDutStqFastTypeQBFPresent HumaDutStqFastTypeQBDReadAt HumaDutStqFastTypeQBDDecoded HumaDutStqFastTypeQBDFinal.
Module StqFastTypeQBFReplay.

Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqFastTypeQBPayloadFault StqFastTypeQBPayloadFinal
 StqFastTypeQBDProducer StqFastTypeQBDClosed.
Local Opaque StqUpdate.port_at StqUpdate.all StqStaReplay.winner StqDataIssue.selected_port.

Definition sources env s j i x :=
 forall a b r h,span env s j i a b -> StqFastTypeQBDReadAt.origin env s a b r h ->
 StqFastTypeQBDReadAt.sources s j i a b x h.
Definition data env s j i x := sources env s j i x \/ StqFastTypeQBDFinal.data env s j i x.
Theorem zero env s j i x : bitSlice x 20 25=0 -> data env s j i x.
Proof. intros Z. left. intros a b r h B O Y. contradiction. Qed.
Theorem present start env s j i a b :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 LdEnable.trap (fst(s j))=false -> span env s j i a b ->
 StqFastTypeQBPayloadControl.present (std s j i) a j.
Proof.
 intros L E N F T B. pose proof (DutEdge.previous _ _ _ _ L) as J.
 pose proof (StqFastTypeQBDDecoded.kind _ _ _ _ _ _ _ J N B) as X.
 pose proof (eq_trans (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 B)))))) X) as K.
 destruct (StqFastTypeQBFNotify.past _ _ _ _ _ _ _ L E N F B K T) as (m&R&U&V).
 exact (StqFastTypeQBFPresent.before _ _ _ _ _ _ _ _ J B R U V).
Qed.
Lemma source start env s j i x :
 DutTrace.legal start env s j -> Priority.event (env j) (env (S j)) (fst(s j)) i ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 (i<8)%nat -> MatchReplay.dispatched s j i=x -> data env s j i x ->
 forall a b,span env s j i a b -> StqFastTypeQBStdControl.producer env s j i a x.
Proof.
 intros L E N F I <- [U|V] a b B.
 - apply (StqFastTypeQBFProducer.producer _ _ _ _ _ _ _ _ L E N F B).
   apply (StqFastTypeQBDReadAt.bound_at _ _ _ _ _ _ _ _ L B). intros r h O.
   exact (conj (StqFastTypeQBDDecoded.decoded _ _ _ _ _ _ _ _ _ L I N B (proj2 O)) (U a b r h B O)).
 - exact (StqFastTypeQBDFinal.source _ _ _ _ _ _ L E N F V _ _ B).
Qed.
Theorem replay start env s j i x :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 LdEnable.trap (fst (s j))=false ->
 StqProtocol.stores (LoadHistory.key (MatchReplay.dispatched s j i))=true ->
 MatchReplay.dispatched s j i=x -> data env s j i x ->
 let w:=StqProtocol.bits (LoadHistory.key x) in
 StqHistory.replayed s j (qid s j i) 2 32 StqWrite.data_in mod 2^w =
 MemStep.operand (fst(s(S j))) i x mod 2^w.
Proof.
 intros L E N F T S0 D V w. pose proof (DutEdge.previous _ _ _ _ L) as O.
 destruct (lifetime _ _ _ _ _ L E N F T S0) as (a&b&B).
 pose proof (present _ _ _ _ _ _ _ L E N F T B) as P.
 destruct (StqFastTypeQBPayloadRoutes.history _ _ _ P) as (m&p&W).
 destruct (StqFastTypeQBStdNormal.matched_issue _ _ _ _ _ _ _ _ _ O N B W) as (R&U&_&Y&Z).
 pose proof (source _ _ _ _ _ _ O E N F (proj1 (RobPhysical.event _ _ _ _ _ L E)) D V a b B m p W R U Y) as G.
 pose proof (StqFastTypeQBPayloadRoutes.data _ _ _ _ _ _ _ m p w _ O B W (conj Z G)) as C.
 pose proof (proj1 (RobPhysical.event _ _ _ _ _ L E)) as I.
 assert (A:0<=w<=32) by (unfold w,StqProtocol.bits;destruct (8227=?LoadHistory.key x),(4131=?LoadHistory.key x);lia).
 apply (proj2 (StqDataHistory.agreement _ _ _ _ _ w _ O (proj1 (held _ _ _ _ _ _ _ O B)) A)).
 apply (proj1 (StqDataIssue.equivalent _ _ _ _ _ _ _ O)).
 apply (proj1 (StqDataResolve.equivalent _ _ _ _ _ _ _ O A)).
 exact (StqFastCombined.store _ _ _ _ _ _ _ _ L (proj1 (proj2 E)) I (proj1 A) C).
Qed.
End StqFastTypeQBFReplay.
