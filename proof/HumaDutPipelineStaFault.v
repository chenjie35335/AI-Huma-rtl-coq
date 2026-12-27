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
From Huma Require Import HumaDutPipelineStaRetry HumaDutPipelineStaTag HumaDutPipelineDataDeniedPulse
 HumaDutPriority HumaDutSlots HumaDutStqFastTypeQNoA HumaDutCsrIrq HumaDutRobDonePhysical
 HumaDutPipelineSyncDrobTag HumaDutPipelineTrapStepRecords.
Module PipelineStaFault.
Import PipelineStaWindow NpcDeepStaTlbCompete WbRobRetained.
Theorem unique init env s j n t m h k i l :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 WbRobGeneration.origin env s j n t m ->
 (S t<h<j)%nat -> pulse (fst(s h)) n i ->
 (S t<k<j)%nat -> pulse (fst(s k)) n l -> h=k /\ i=l.
Proof.
 intros L N O U A K B.
 pose proof (window _ _ _ _ _ _ _ L N O _ _ U A) as X.
 pose proof (window _ _ _ _ _ _ _ L N O _ _ K B) as Y.
 pose proof (proj2 (proj2 (proj1 (proj2 X)))) as P.
 pose proof (proj2 (proj2 (proj1 (proj2 Y)))) as Q.
 assert (E:slot (fst(s h)) i=slot (fst(s k)) l) by congruence.
 destruct A as (I & R & _). destruct B as (J & V & _).
 destruct (Nat.lt_trichotomy h k) as [Z|[Z|Z]].
 - exact (False_rect _ (PipelineStaRetry.different _ _ _ _ _ _ _ _ _ L N O K Y h i l
      ltac:(lia) I R E J V eq_refl)).
 - subst h. split;[reflexivity|].
   destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ k L ltac:(lia))) as [d H].
   exact (PipelineStaUnique.unique _ _ _ _ _ _ _ _ _ L N O K Y k i l ltac:(lia) I J
     (contains _ _ _ _ H (proj1 Y) I R E) (contains _ _ _ _ H (proj1 Y) J V eq_refl)).
 - exact (False_rect _ (PipelineStaRetry.different _ _ _ _ _ _ _ _ _ L N O U X k l i
      ltac:(lia) J V (eq_sym E) I R eq_refl)).
Qed.
Theorem marked init env s j k l n t m:
 DutTrace.legal init env s (S j) ->
 Priority.event (env j) (env(S j)) (fst(s j)) (Slots.slot (env(S j))) ->
 StqFastTypeQNoA.rv32im s j ->
 CsrIrq.synchronous (fst(s j))=true -> word (fst(s j)) 89888=16 ->
 n=RobPhysical.index (fst(s j)) (Slots.slot (env(S j))) ->
 WbRobGeneration.origin env s j n t m -> (S t<k<j)%nat ->
 (l<3)%nat -> request (fst(s k)) l ->
 pick (fst(s k)) 7 (NpcDeepStaTlbPins.rob (NpcDeepStaTlbOwner.lane_at l))=Z.of_nat n ->
 LoadLogic.flag (fst(s k)) (ReadZero.id (NpcDeepStaTlbOwner.fault l))=true.
Proof.
 intros L E N Y G Eq O K I V Id. apply not_false_iff_true. intro D.
 pose proof (DutEdge.previous _ _ _ _ L) as J.
 apply (PipelineStaTag.required _ _ _ _ _ _ _ L E N Y G Eq O).
 intros h H i (R&A&B&C).
 destruct (unique _ _ _ _ _ _ _ h k i l J (StqFastTypeQNoA.plain _ _ _ _ J N)
   O H (conj R (conj A B)) K (conj I (conj V Id))) as [-> ->]. congruence.
Qed.
Theorem store init env s j k l n t m:
 DutTrace.legal init env s (S j) ->
 Priority.event (env j) (env(S j)) (fst(s j)) (Slots.slot (env(S j))) ->
 StqFastTypeQNoA.rv32im s j ->
 CsrIrq.synchronous (fst(s j))=true -> PipelineTrapStepRecords.page s j ->
 n=RobPhysical.index (fst(s j)) (Slots.slot (env(S j))) ->
 WbRobGeneration.origin env s j n t m -> (S t<k<j)%nat ->
 (l<3)%nat -> request (fst(s k)) l ->
 pick (fst(s k)) 7 (NpcDeepStaTlbPins.rob (NpcDeepStaTlbOwner.lane_at l))=Z.of_nat n ->
 PipelineDataDeniedPulse.fault (fst(s k)) (l+4)%nat.
Proof.
 intros L E N Y Pg Eq O K I V Id.
 pose proof (PipelineSyncDrobTag.store _ _ _ _ _ _ _ _ _ L E N Y Pg Eq O K I V Id) as G.
 pose proof (marked _ _ _ _ _ _ _ _ _ L E N Y G Eq O K I V Id) as F.
 destruct l as [|[|[|l]]];[exact F|exact F|exact F|lia].
Qed.
End PipelineStaFault.
