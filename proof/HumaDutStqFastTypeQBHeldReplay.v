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

From Huma Require Import HumaDutRobDonePhysical.

From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqDataIssue
 HumaDutStqFastTypeQBStdNormal HumaDutStqStaFields HumaDutStqDataHistory HumaDutStqDataIssue.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutStqFastTypeQBPayloadRoutes .

From Huma Require Import HumaDutStqFastTypeQBStdNormal.

From Huma Require Import HumaDutStqDataIssue HumaDutStqFastTypeQBStdNormal.

From Huma Require Import HumaDutStqFastTypeQBPayloadRoutes.

From Huma Require Import HumaDutStqFastTypeQBPayloadRoutes HumaDutStqDataResolve
 HumaDutStqDataHistory HumaDutMemStep HumaDutStqDataIssue HumaDutStqHistory HumaDutStqUpdate
 HumaDutStqWrite.
From Huma Require Import HumaDutStqFastTypeQBUnited.

From Huma Require Import HumaDutStqFastTypeQBHeldControl HumaDutStqFastTypeQBFReplay
 HumaDutStqDataSource HumaDutStqDataProducer HumaDutStqDataStage HumaDutStqDataSelect
 HumaDutStqDataVersion HumaDutStqDataResolve.
Module StqFastTypeQBHeldReplay.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqFastTypeQBPayloadRoutes.
Local Opaque StqUpdate.port_at StqUpdate.all StqStaReplay.winner StqDataIssue.selected_port.
Definition pointwise env s j i x :=
 forall a b k p w,span env s j i a b -> last (std s j i) a j k p -> 0<=w ->
 StqDataProducer.result s k p mod 2^w=
 StqDataVersion.fetch s (StqDataVersion.rs2 (fst(s j)) j i x) mod 2^w.
Definition data env s j i x :=
 (StqFastTypeQBHeldControl.inputs env s j i x \/ pointwise env s j i x) \/ StqFastTypeQBFReplay.data env s j i x.
Lemma write start env s j i a b k p w v :
 DutTrace.legal start env s j -> span env s j i a b -> last (std s j i) a j k p ->
 StqWrite.flag_of (fst (s (S k))) (StqDataSource.rmw (StqDataStage.tag (StqDataSelect.lane p)))=false ->
 StqDataProducer.result s k p mod 2^w=v mod 2^w ->
 StqDataResolve.agrees env s j (qid s j i) w v.
Proof.
 intros L B [X [W R]] Z E. destruct (data_hit _ _ _ _ _ _ _ _ _ L B X W) as (_&[G U]&_).
 pose proof (unchanged _ _ _ _ _ _ B) as F. unfold std in W,R.
 assert (A:forall t,(S k<t<=j)%nat -> StqDataResolve.agrees env s t (qid s j i) w v).
 { intro t. induction t as [|t IH];intro Y;[lia|].
   cbn [StqDataResolve.agrees]. rewrite F by lia.
   destruct (Nat.eq_dec t (S k)) as [->|N].
   - rewrite W. unfold StqDataResolve.sample. rewrite Z. cbn [StqDataResolve.reads]. rewrite G,U. exact E.
   - rewrite (R t ltac:(lia)). apply IH;lia. }
 apply A;lia.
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
 destruct V as [V|V];[|exact (StqFastTypeQBFReplay.replay _ _ _ _ _ _ L E N F T S0 D V)].
 destruct (lifetime _ _ _ _ _ L E N F T S0) as (a&b&B).
 pose proof (StqFastTypeQBFReplay.present _ _ _ _ _ _ _ L E N F T B) as P.
 destruct (StqFastTypeQBPayloadRoutes.history _ _ _ P) as (m&p&W).
 destruct (StqFastTypeQBStdNormal.matched_issue _ _ _ _ _ _ _ _ _ O N B W) as (R&U&_&Y&Z).
 pose proof (proj1 (RobPhysical.event _ _ _ _ _ L E)) as I.
 assert (A:0<=w<=32) by (unfold w,StqProtocol.bits;destruct (8227=?LoadHistory.key x),(4131=?LoadHistory.key x);lia).
 apply (proj2 (StqDataHistory.agreement _ _ _ _ _ w _ O (proj1 (held _ _ _ _ _ _ _ O B)) A)).
 apply (proj1 (StqDataIssue.equivalent _ _ _ _ _ _ _ O)).
 apply (proj1 (StqDataResolve.equivalent _ _ _ _ _ _ _ O A)).

 rewrite (StqDataVersion.operand _ _ _ _ _ _ L (proj1 (proj2 E)) I).
 refine (write _ _ _ _ _ _ _ _ _ _ _ O B W Z _).
 destruct V as [V|V];[|exact (V _ _ _ _ _ B W (proj1 A))].
 exact (StqFastTypeQBHeldControl.issued _ _ _ _ _ _ _ _ _ _ _ O E I N F B D V W (proj1 A)).
Qed.
End StqFastTypeQBHeldReplay.
