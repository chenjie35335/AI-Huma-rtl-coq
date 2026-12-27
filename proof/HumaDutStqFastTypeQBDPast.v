From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutMatchPath.
From Huma Require Import HumaDutSqNextControl.
From Huma Require Import HumaDutStqUpdate.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutNpc.
From Huma Require Import HumaDutStqFastTypeQOwned.

From Huma Require Import HumaDutStqFastTypeQPendingTools.

From Huma Require Import HumaDutStqFastTypeQOwned.

From Huma Require Import HumaDutNpcDeepJalFront.
From Huma Require Import HumaDutNpcDeepLifeWait.
From Huma Require Import HumaDutStqFastTypeQBPaidResident HumaDutNpcDeepLifeWait.

From Huma Require Import HumaDutStqFastTypeQBPaidSeen.

From Huma Require Import HumaDutNpcDeepLifeWait.

From Huma Require Import HumaDutMatchPath.
From Huma Require Import HumaDutStqFastTypeQBPaidResident.
From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqDataIssue HumaDutStqStaFields
 HumaDutStqDataIssue.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge.
From Huma Require Import HumaDutStqFastTypeQBPayloadRoutes.
From Huma Require Import HumaDutStqFastTypeQBPayloadControl.

From Huma Require Import HumaDutStqFastTypeQBPayloadFault HumaDutStqFastTypeQBPayloadValid.
From Huma Require Import HumaDutStqFastTypeQBPayloadSeen.

From Huma Require Import HumaDutStqFastTypeQBStdCause.

From Huma Require Import HumaDutStqDataIssue.

From Huma Require Import HumaDutNpcDeepLifeWait HumaDutStqFastTypeQBSingleSurvive.
From Huma Require Import HumaDutStqFastTypeQBSingleExit HumaDutStqFastTypeQBSingleEvent
 HumaDutStqFastTypeQBPaidResident HumaDutStqFastTypeQBPaidSeen HumaDutStqFastTypeQBPayloadPending
 HumaDutStqFastTypeQBPayloadSeen HumaDutStqFastTypeQPendingTools.
From Huma Require Import HumaDutStqFastTypeQBDBound HumaDutStqFastTypeQBPayloadValid HumaDutStqFastTypeQBPayloadRoutes.
From Huma Require Import HumaDutStqFastTypeQBUnited.
Module StqFastTypeQBDPast.

Import StqFastTypeQBDBound StqFastTypeQBPayload StqFastTypeQBPayloadAge StqFastTypeQBPayloadFault
 StqFastTypeQBPayloadValid StqFastTypeQBPayloadRoutes StqFastTypeQPendingTools
 StqFastTypeQBSingleEvent.
Local Opaque StqUpdate.port_at StqUpdate.all StqStaReplay.winner StqDataIssue.selected_port.
Lemma before start env s j i a b k :
 DutTrace.legal start env s j -> span env s j i a b -> (a<k<j)%nat ->
 pending (fst (s k)) (qid s j i)=true -> fault (fst(s j)) (qid s j i)=false ->
 StqFastTypeQBPayloadControl.present (std s j i) a j.
Proof.
 intros O B X H V. set (q:=qid s j i) in *.
 pose proof (proj1 (held _ _ _ _ _ _ _ O B)) as Q. change (0<=q<64) in Q.
 assert (Y:forall t,(k<=t<=j)%nat -> fault (fst (s t)) q=false -> available (fst (s t)) q 3=true).
 { intros t [W R]. revert R. induction W as [|t W IH];intro R.
   - apply (StqFastTypeQBPayloadPending.required _ _ _ _ _ (MatchPath.earlier _ _ _ _ k O R) ltac:(lia) Q H).
   - pose proof (MatchPath.earlier _ _ _ _ (S t) O R) as U.
     rewrite (proj1 (StqFastTypeQBPayloadFault.step _ _ _ _ _ U Q)),
       (proj2 (StqFastTypeQBPayloadValid.step _ _ _ _ _ U Q)).
     unfold StqFastTypeQBPayloadFault.set,more.
     assert (A:SqNextControl.fresh (fst (s t)) q=false) by exact (unchanged _ _ _ _ _ _ B t ltac:(lia)).
     rewrite A,orb_false_iff. intros [_ D]. rewrite (IH ltac:(lia) D). reflexivity. }
 exact (proj1 (proj2 (StqFastTypeQBPayloadSeen.reached _ _ _ _ _ _ _ O B)) (Y j ltac:(lia) V)).
Qed.
Theorem event start env s q n t k i :
 DutTrace.legal start env s (S q) -> StqFastTypeQPlain.no_atomic s q -> StqFastTypeQBUnited.pending env s q ->
 StqFastTypeQBSingleExit.retired env s q n (S t) k ->
 (k<8)%nat -> StqFastTypeQBStdCause.dispatched (fst(s(S t))) i k ->
 exists h,span env s q h (S t) k /\ (fault (fst(s q)) (qid s q h)=false -> StqFastTypeQBPayloadControl.present (std s q h) (S t) q).
Proof.
 intros L N F (h&E&<-&Z&B) K I. pose proof (DutEdge.previous _ _ _ _ L) as J.
 pose proof (proj1 (StqFastTypeQBSingleSurvive.branch _ _ _ _ J N F)) as D.
 destruct (StqFastTypeQOwned.selected _ _ _ _ _ h L E D (le_n _)) as (a&b&A&P).
 destruct (StqFastTypeQBPaidSeen.unique _ _ _ _ _ _ _ _ _ J B (StqFastTypeQBPaidResident.location _ _ _ _ _ _ _ J P)) as [<- <-].
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ (S t) J ltac:(lia))) as [d H].
 destruct (issue _ _ _ _ H K I) as (Y0&W&[Y|Y]&_).
 2:{ exfalso. exact (N _ _ A Y0 W Y). }
 assert (V:Npc.ty (fst(s q)) h=6).
 { rewrite (proj1 (proj2 (proj2 (proj2 (proj2 P))))). exact Y. }
 pose proof (interval _ _ _ _ _ _ _ L E N F A P V) as C.
 exists h. split;[exact C|].
 destruct (Frame.at_edge _ _ _ _ J) as [g G].
 destruct (past _ _ _ _ _ _ _ L E N F C V (NpcDeepLifeWait.no_irq _ _ G Z)) as (r&R&U).
 exact (before _ _ _ _ _ _ _ _ J C R U).
Qed.
End StqFastTypeQBDPast.
