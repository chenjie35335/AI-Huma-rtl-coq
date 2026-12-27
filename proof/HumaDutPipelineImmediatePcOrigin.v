From Coq Require Import Lia ZArith.
From Huma Require Import HumaDutTrace HumaDutMatchFront HumaDutBus HumaDutFrontRetired
 HumaDutMatchRobPath HumaDutMatchFtqRead HumaDutMatchReplay HumaDutGprOrigin HumaDutGprOriginLink
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutRobDoneCursor HumaDutPipelineTimes
 HumaDutPipelineRetired HumaDutNpcDeepStable HumaDutWbRobRetained.
Import Bus MatchFront MatchFtqRead.
Local Open Scope Z_scope.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchDecodeBus HumaDutMatchLatch
 HumaDutMatchExtract HumaDutWbRobNonzero.
From Huma Require Import HumaDutMatchFtqOrigin.
Module PipelineImmediatePcOrigin.
Lemma origin init env s j i t m :
 DutTrace.legal init env s j -> (i<8)%nat -> GprOrigin.source s j i<>0 ->
 FrontRetired.route env s j i ->
 WbRobNonzero.allocated_lane s j (RobPhysical.index (cycle s j) i) t m ->
 let z:=word (cycle s t) (MatchDecodeBus.in_key m) in
 MatchExtract.cut z 118 6=ftq (cycle s j) i /\ MatchExtract.cut z 115 3=lane (cycle s j) i /\
 exists a h, MatchPipeEdge.rename_time env s (S t)=Some a /\ (h<=a)%nat /\
 MatchFtqOrigin.last_write s j (ftq (cycle s j) i) h.
Proof.
 intros L I N (a&b&h&q&R&(NZ&Q&D)&O&P&U) A z.
 destruct (MatchRobPath.bounds _ _ _ _ _ _ R) as [M B].
 destruct (FrontRetired.select _ _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) M O NZ)
   as (v&Z0&_&_&Hit&C).
 pose proof Q as Q0. rewrite C in Q0. change (word (cycle s h) 255825=ftq (cycle s j) i) in Q0.
 destruct (PipelineRetired.chosen_source _ _ _ _ _ _ _ L R) as (u&J&X&T&_&F).
 pose proof (PipelineTimes.rename_bounds _ _ _ _ T) as Y.
 destruct j as [|j];[lia|].
 unfold PipelineRetired.last_slot in F. unfold MatchReplay.at_cycle in F,X.
 rewrite (GprOriginLink.row_id _ _ _ _ _ L I),
     (GprOriginLink.retained _ _ _ _ (RobPhysical.index (fst (s (S j))) i) L
       (proj1 (RobPort.coordinates _ _ (RobCursor.on_trace _ _ _ _ L) I)) N), Nat2Z.id in F,X.
 assert (A0:WbRobNonzero.allocated_lane s (S j) (RobPhysical.index (cycle s (S j)) i) u b).
 { exact (conj (conj J F) X). }
 destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ L A0 A) as [-> ->].
 pose proof (MatchPipeEdge.replay _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ t L ltac:(lia)) M) as K.
 rewrite T in K. change (MatchLatch.packet z=MatchDecodeBus.queued (cycle s a) m) in K.
 rewrite <- K in Q,D. split;[exact Q|]. split;[exact D|].
 exists a,h. split;[exact T|]. split;[exact Z0|].
 rewrite <-Q0. split;[lia|exact (conj Hit U)].
Qed.
Lemma address init env s j i t m :
 DutTrace.legal init env s j -> (i<8)%nat -> GprOrigin.source s j i<>0 ->
 FrontRetired.route env s j i ->
 WbRobNonzero.allocated_lane s j (RobPhysical.index (cycle s j) i) t m ->
 let z:=word (cycle s t) (MatchDecodeBus.in_key m) in
 MatchExtract.cut z 118 6=ftq (cycle s j) i /\ MatchExtract.cut z 115 3=lane (cycle s j) i /\
 NpcDeepStable.retained s (S t) j (ftq (cycle s j) i).
Proof.
 intros L I N R A z.
 destruct (origin _ _ _ _ _ _ _ L I N R A) as (Q&D&a&h&T&Z0&_&_&U).
 pose proof (PipelineTimes.rename_bounds _ _ _ _ T) as Y.
 split;[exact Q|]. split;[exact D|]. intros u W. apply U. lia.
Qed.
End PipelineImmediatePcOrigin.
