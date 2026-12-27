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
From Huma Require Import HumaDutEdge HumaDutRobDoneBase.

From Huma Require Import HumaDutWbRobEnqueue HumaDutRobDoneEnqueue HumaDutRobDoneHistory.

From Huma Require Import HumaDutWbRobEnqueue.

From Huma Require Import HumaDutRobDoneHistory HumaDutStqFastTypeQBBirth.

From Huma Require Import HumaDutStqFastTypeQBOrder HumaDutStqFastTypeQRAge HumaDutStqFastTypeQRing
 HumaDutRobDoneCapacity.

From Huma Require Import HumaDutNpcDeepTagOrder HumaDutWbRobGeneration HumaDutRobDonePhysical 
 HumaDutFrontRetired HumaDutStqFastTypeQNoA HumaDutSharedIssue HumaDutRobDoneSpan
 HumaDutContNextGate HumaDutCsrPathIqOrdered HumaDutRetire.
From Huma Require Import HumaDutPipelineAdjacentRob HumaDutStqFastTypeQBNoKill HumaDutRobDoneTally HumaDutRobDoneOccupancy HumaDutRobDoneRecovery HumaDutMatchPath.
From Huma Require Import HumaDutPipelineAdjacentDecode HumaDutPipelineAdjacentTail
 HumaDutStqFastTypeQBDispatchOrder HumaDutStqFastTypeQBSpan HumaDutStqFastTypeQBPipeLive
 HumaDutStqFastTypeQBOrigin HumaDutStqFastTypeQBTime HumaDutMatchPipeEdge
 HumaDutNpcDeepJalIbAgePop HumaDutStqFastTypeQBFire HumaDutMatchDecodeBus.
From Huma Require Import HumaDutPipelineAdjacentLane HumaDutStqFastTypeQRRepair HumaDutRobDoneRoom HumaDutLoadCore HumaDutBus HumaDutPc HumaDutRobDoneProgress HumaDutRobDoneCursor.
From Huma Require Import HumaDutNpcDeepJalIbAgeNext HumaDutNpcDeepJalIbAgeLive HumaDutNpcDeepJalIbAgeTail HumaDutNpcDeepJalIbAgeLaunch.

From Huma Require Import HumaDutWbRobRetained HumaDutPipelineLastIdle HumaDutPipelineCrossRob
 HumaDutPipelineAdjacentRepair HumaDutContLast.

From Huma Require Import HumaDutPipelineCrossCut.

Module PipelineCrossRepair.
Import StqFastTypeQRing StqFastTypeQRAge StqFastTypeQBBirth RobEnqueue RobCapacity NpcDeepTagOrder
 StqFastTypeQBNoKill StqFastTypeQBOrder LoadLogic MatchDecodeBus PipelineAdjacentRepair StqFastTypeQBOrigin MatchPipeEdge NpcDeepJalIbAgePop.
Theorem split_path init env s j q r n a b t m h p :
 DutTrace.legal init env s j -> (q<=j)%nat -> branch env s q r a b -> branch env s j n t m ->
 PipelineCrossCut.relation env s q r a b t m -> rename_time env s a=Some h -> rename_time env s t=Some p ->
 safe env s h t \/ exists x,(a<x<p)%nat /\ (x<q)%nat /\ NpcDeepJalIbAgeNext.clear (fst(s x))=true /\
   slot (fst(s x))=r /\ (forall k,(x<k<p)%nat -> NpcDeepJalIbAgeLive.running env s k=true /\ pop (fst(s k))=0) /\ m=O.
Proof.
 intros L Q0 B T Rel H P. pose proof (proj1 (proj1 T)) as U.
 pose proof (MatchPath.earlier _ _ _ _ t L ltac:(lia)) as K.
 pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ H) as E.
 pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ P) as D.
 pose proof (StqFastTypeQBSpan.dispatch_safe _ _ _ _ _ _ (MatchPath.earlier _ _ _ _ a L
   ltac:(pose proof (proj1 (proj1 B));lia)) ltac:(lia) (proj1 (proj2 B)) H) as W.
 destruct Rel as [[-> _]|[Z (c&A&J&R&[No Does])]];[now left|].
 destruct (PipelineAdjacentRepair.tail init env s c r a b (MatchPath.earlier _ _ _ _ c L ltac:(lia)) ltac:(lia)
    (conj (CsrPathIqOrdered.truncate env s a c q r ltac:(lia) (proj1 B)) (proj2 B)) R) as [V|(x&G0)].
 - left. intros y Y. destruct (Nat.lt_ge_cases y a);[apply W;lia|].
   destruct (Nat.lt_ge_cases y c);[apply V|apply No];lia.
 - right. destruct G0 as (G1&G2&G3&G4&G5).
   assert (G:recovered env s r a t x).
   { split;[lia|]. split;[exact G2|]. split;[exact G3|]. split.
     - intros y Y. destruct (Nat.lt_ge_cases y c);[apply G4|apply No];lia.
     - intros y Y. destruct (Nat.lt_ge_cases y c);[apply G5|apply Does];lia. }
   pose proof (empty _ _ _ _ _ _ _ _ _ K (proj1 (proj2 T)) P G Z) as (X&Y&M).
   destruct G as (G&F&Q&V&_). exists x. split;[lia|]. split;[lia|]. split.
   + destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ x K ltac:(lia))) as [d O0].
     destruct (NpcDeepJalIbAgeNext.clear _) eqn:C;[reflexivity|].
     rewrite (proj2 (NpcDeepJalIbAgeTail.normal _ _ O0 C)) in F. discriminate.
   + refine (conj Q (conj _ M)). intros k I. split;[|exact (Y k I)].
     destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ k K ltac:(lia))) as [d O0].
     destruct (V k ltac:(lia)) as [R0 S0].
     unfold NpcDeepJalIbAgeLive.running. change (powered (env k) && negb (NpcDeepJalIbAgeNext.clear (fst(s k)))=true).
     rewrite R0,(NpcDeepJalIbAgeLaunch.normal _ _ O0 S0). reflexivity.
Qed.
End PipelineCrossRepair.

