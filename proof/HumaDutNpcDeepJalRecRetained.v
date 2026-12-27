From Coq Require Import Lia ZArith.
From Huma Require Import HumaDutTrace HumaDutMatchFront HumaDutBus HumaDutFrame HumaDutEdge HumaDutFrontRetired HumaDutMatchRobPath
 HumaDutMatchFtqRead HumaDutMatchRead HumaDutMatchReplay HumaDutGprOrigin HumaDutGprOriginLink
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutRobDoneCursor HumaDutPipelineTimes HumaDutPipelineRetired
 HumaDutNpcNextOrigin HumaDutNpcDeepRecord HumaDutNpcDeepStable HumaDutWbRobRetained
 HumaDutNpcDeepJalIbOrigin HumaDutNpcDeepJalIbQueue HumaDutWbRobEdge HumaDutGprOriginMatch.
Import Frame Bus MatchFront MatchFtqRead NpcDeepJalIbOrigin NpcDeepJalIbQueue.
Local Open Scope Z_scope.
Module NpcDeepJalRecRetained.
Theorem retained init env s j i k l :
 DutTrace.legal init env s j -> (i<8)%nat -> GprOrigin.source s j i<>0 ->
 FrontRetired.route env s j i -> NpcDeepRecord.source s j (cycle s j) i (S k) l ->
 NpcDeepStable.retained s k j (ftq (cycle s j) i).
Proof.
 intros L I N (a&m&h&q&R&(NZ&Q&_)&O&P&U) D.
 destruct (NpcNextOrigin.source _ _ _ _ _ D) as (B&F&_).
 destruct (MatchRobPath.bounds _ _ _ _ _ _ R) as [M A].
 destruct (FrontRetired.select _ _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) M O NZ)
   as (v&Z0&_&_&_&C).
 rewrite C in Q. change (word (cycle s h) 255825=ftq (cycle s j) i) in Q.
 destruct (PipelineRetired.held_source _ _ _ _ _ _ _ L R) as (t&J&X&T&_&E&_).
 pose proof (PipelineTimes.rename_bounds _ _ _ _ T) as Y.
 destruct j as [|j];[lia|].
 unfold MatchReplay.at_cycle in E.
 rewrite (GprOriginLink.row_id _ _ _ _ _ L I),
     (GprOriginLink.retained _ _ _ _ (RobPhysical.index (fst (s (S j))) i) L
       (proj1 (RobPort.coordinates _ _ (RobCursor.on_trace _ _ _ _ L) I)) N), Nat2Z.id in E.
 assert (K:(S t<=k)%nat).
 { destruct (Nat.le_gt_cases (S t) k) as [K|K];[exact K|].
   pose proof (F (S t) ltac:(lia)) as G. unfold cycle,MatchReplay.at_cycle in G. congruence. }
 intros u W. rewrite <-Q. apply U. lia.
Qed.
End NpcDeepJalRecRetained.
