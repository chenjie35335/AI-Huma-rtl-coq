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

From Huma Require Import HumaDutStqStaRequest.

From Huma Require Import HumaDutStqStaHistory HumaDutStqStaStage HumaDutStqStaFields.
From Huma Require Import HumaDutNpcDeepStaTlbLane.
From Huma Require Import HumaDutStqFastTypeQBPayload
 HumaDutStqFastTypeQBPayloadAge HumaDutStqFastTypeQBPayloadRoutes HumaDutStqFastTypeQBSingleControl
 HumaDutStqFastTypeQBSingleUnique HumaDutStqFastTypeQBSingleClosed HumaDutStqFastTypeQPlain
 HumaDutFrontRetired HumaDutNpcDeepStaTlbStore HumaDutMatchPath.
From Huma Require Import HumaDutStqFastTypeQBPayloadReady HumaDutStqFastTypeQBPayloadValid
 HumaDutStqFastTypeQBPayloadFault HumaDutStqStaResult HumaDutNpcDeepStaTlbMode HumaDutSqNextControl HumaDutEdge HumaDutStqUpdate.
Module NpcDeepStaTlbFinished.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqFastTypeQBPayloadFault.
Local Opaque StqUpdate.port_at StqStaReplay.winner.
Lemma retained init env s j i a b m p k n:
 DutTrace.legal init env s j -> span env s j i a b -> last (sta env s j i) a j m p ->
 (S m<=k<j)%nat -> NpcDeepStaTlbStore.selected env s j i k n ->
 forall t,(k<t<=j)%nat -> physical (fst(s t)) (qid s j i)=true.
Proof.
 intros L B [[M _] [_ A]] R [_ [G [V _]]] t [T U].
 pose proof (proj1 (held _ _ _ _ _ _ _ L B)) as Q. change (0<=qid s j i<64) in Q.
 revert U. induction T as [|t T IH];intro U.
 - pose proof (MatchPath.earlier _ _ _ _ (S k) L U) as D.
   rewrite (proj2 (StqFastTypeQBPayloadFault.step _ _ _ _ _ D Q)). unfold done.
   assert (F:SqNextControl.fresh (fst(s k)) (qid s j i)=false)
     by exact (StqFastTypeQBPayloadRoutes.unchanged _ _ _ _ _ _ B k ltac:(lia)).
   rewrite F,(StqFastTypeQBPayloadReady.receipt _ _ _ _ _ (DutEdge.previous _ _ _ _ D) Q).
   unfold StqStaResult.returned. cbv beta zeta. unfold IFW in *. rewrite G. unfold NpcDeepStaTlbMode.valid in V. cbn beta iota. rewrite V. reflexivity.
 - pose proof (MatchPath.earlier _ _ _ _ (S t) L U) as D.
   rewrite (proj2 (StqFastTypeQBPayloadFault.step _ _ _ _ _ D Q)). unfold done.
   assert (F:SqNextControl.fresh (fst(s t)) (qid s j i)=false)
     by exact (StqFastTypeQBPayloadRoutes.unchanged _ _ _ _ _ _ B t ltac:(lia)).
   unfold sta in A. rewrite F,(StqFastTypeQBPayloadValid.sta_route _ _ _ _ _ (DutEdge.previous _ _ _ _ D) Q),
     (A t ltac:(lia)),(IH ltac:(lia)),Bool.orb_true_r. reflexivity.
Qed.
End NpcDeepStaTlbFinished.
