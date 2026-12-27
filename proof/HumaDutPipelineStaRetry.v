From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

Import Bus.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutStq.

Import Stq StqWrite.

From Huma Require Import HumaDutStqStaRequest.
From Huma Require Import HumaDutStqFastTypeQBReplay.
From Huma Require Import HumaDutStqFastTypeQBTarget.
From Huma Require Import HumaDutStqFastTypeQBChoice.
From Huma Require Import HumaDutStore HumaDutStqFastTypeQBPort HumaDutStqStaHistory HumaDutStqStaStage
 HumaDutStqStaFields HumaDutStqStaDeferred HumaDutReadRoute HumaDutSelect HumaDutStqFastTypeQBPayloadValid.
From Huma Require Import HumaDutNpcDeepStaTlbRetry HumaDutNpcDeepStaTlbGuard HumaDutMemReadyStore.
From Huma Require Import HumaDutEdge HumaDutWbRobRetained HumaDutWbRobGeneration HumaDutWbRobEnqueue
 HumaDutWbRobOwner HumaDutWbRobEdge HumaDutStqFastTypeQPlain HumaDutStqFastTypeQIdentity
 HumaDutStqFastTypeQExact HumaDutStqFastTypeQBWidthHistory HumaDutStqFastTypeQBPayloadAge
 HumaDutStqFastTypeQBPayloadValid HumaDutStqFastTypeQBPayloadSeen HumaDutStqFastTypeQBPayloadFault
 HumaDutStqFastTypeQBSingleUnique HumaDutNpcDeepStaTlbCompete HumaDutNpcDeepStaTlbPeek
 HumaDutNpcDeepStaTlbDirect HumaDutNpcDeepStaTlbOrigin HumaDutNpcDeepStaTlbVaddr
 HumaDutNpcDeepStaTlbRouteVA HumaDutNpcDeepStaTlbOwner HumaDutNpcDeepStaTlbPins
 HumaDutPipelineDrobStaFlag HumaDutPipelineStaChoice HumaDutSqNextControl HumaDutStqUpdate HumaDutLoadCore.
From Huma Require Import HumaDutPipelineStaWindow HumaDutPipelineStaRank HumaDutPipelineStaExclusive
 HumaDutStqStaTrRows HumaDutStqStaTrMux HumaDutStqStaResult HumaDutStqFastTypeQBSingleMiss
 HumaDutStqFastTypeQBPayloadPins HumaDutStqFastTypeQBPayloadReady HumaDutReadZero.
From Huma Require Import HumaDutPipelineStaUnique HumaDutPipelineStaAnswer.
Module PipelineStaRetry.
Import PipelineStaWindow PipelineStaUnique NpcDeepStaTlbCompete WbRobRetained
 StqFastTypeQBPayloadValid StqFastTypeQBPayloadFault.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j n t m k:nat) (q:Z).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQPlain.no_atomic s j.
Hypothesis O:WbRobGeneration.origin env s j n t m.
Hypothesis K:(S t<k<j)%nat.
Hypothesis W:kept s t k n m q.
Lemma closed h i : (S t<h<k)%nat -> (i<3)%nat -> request (fst(s h)) i -> slot (fst(s h)) i=q ->
 seen env s t q k /\ (physical (fst(s k)) q=true \/ fault (fst(s k)) q=true).
Proof.
 intros U I R E. pose proof (proj1 W) as Q.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ h L ltac:(lia))) as [d H].
 pose proof (contains _ _ _ _ H Q I R E) as A.
 assert (Sel:StqStaTrMux.pick (fst(s h)) q=Some (PipelineStaAnswer.outcome i)).
 { apply (PipelineStaAnswer.selected _ _ _ I). intros l J. split;[|intros <-;exact A].
   intro V. exact (unique _ _ _ _ _ _ _ _ _ L N O K W h i l ltac:(lia) I J A V). }
 pose proof (PipelineStaAnswer.answered _ _ H _ _ Q I R Sel) as Ans.
 assert (Prior:exists v p,(S t<v<=h)%nat /\ StqStaReplay.winner env s v q=Some p).
 { destruct (classify _ _ _ _ _ _ _ _ _ L K W h i ltac:(lia) I A) as [[(v&p&B&D) _]|[X _]].
   - exists v,p. split;[lia|exact D].
   - destruct (StqStaReplay.winner env s h q) as [p|] eqn:Z;[exists h,p;split;[lia|exact Z]|contradiction]. }
 destruct Prior as (v&p&B&D).
 split;[exists v,p;split;[lia|exact D]|].
 assert (Hold:forall u,(h<u<=k)%nat ->
   physical (fst(s u)) q=true \/ fault (fst(s u)) q=true).
 { intros u [T F]. revert F. induction T as [|u T IH];intro F.
   - destruct (StqFastTypeQBPayloadFault.step _ _ _ h q (prefix _ _ _ _ (S h) L ltac:(lia)) Q) as [X Y].
     rewrite X,Y. unfold done,set. rewrite (proj1 (proj2 (proj2 W)) h U).
     destruct Ans as [M|M];[right|left];rewrite M;reflexivity.
   - destruct (StqFastTypeQBPayloadFault.step _ _ _ u q (prefix _ _ _ _ (S u) L ltac:(lia)) Q) as [X Y].
     rewrite X,Y. unfold done,set. rewrite (proj1 (proj2 (proj2 W)) u ltac:(lia)).
     destruct (IH ltac:(lia)) as [M|M].
     + left. rewrite (sta_route _ _ _ _ _ (prefix _ _ _ _ u L ltac:(lia)) Q),
         (single _ _ _ _ _ _ _ L N O _ _ K W v u p ltac:(lia) ltac:(lia) D),M.
       rewrite orb_true_r;reflexivity.
     + right. rewrite M,orb_true_r. reflexivity. }
 exact (Hold k ltac:(lia)).
Qed.
Lemma different h i l : (S t<h<k)%nat -> (i<3)%nat -> request (fst(s h)) i -> slot (fst(s h)) i=q ->
 (l<3)%nat -> request (fst(s k)) l -> slot (fst(s k)) l=q -> False.
Proof.
 intros U I R E J V X. destruct (closed h i U I R E) as [Seen C].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ k L ltac:(lia))) as [d H].
 pose proof (contains _ _ _ _ H (proj1 W) J V X) as A.
 destruct (classify _ _ _ _ _ _ _ _ _ L K W k l ltac:(lia) J A) as [(_&_&P&F)|[Y _]].
 - destruct C;congruence.
 - exact (Y (never _ _ _ _ _ _ _ _ _ L N O K W k ltac:(lia) Seen)).
Qed.
End Run.
End PipelineStaRetry.
