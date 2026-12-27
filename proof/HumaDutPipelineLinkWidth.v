From Coq Require Import Lia ZArith.
From Huma Require Import HumaDutTrace HumaDutMatchFront HumaDutBus HumaDutFrontRetired
 HumaDutMatchFtqRead HumaDutGprOrigin HumaDutRobDonePhysical HumaDutPipelineTimes
 HumaDutWbRobRetained.
Import Bus MatchFront MatchFtqRead.
Local Open Scope Z_scope.
From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchExtract HumaDutWbRobNonzero.
From Huma Require Import HumaDutMatchFtqOrigin.
From Huma Require Import HumaDutPipelineImmediatePcOrigin HumaDutPclenRead HumaDutPclenOrigin
 HumaDutPclenShared HumaDutPipelineLinkHold HumaDutFrontTranslation HumaDutSlots HumaDutEdge
 HumaDutStq HumaDutStqWrite HumaDutWbRobOrdinary.
Module PipelineLinkWidth.
Import PipelineLinkHold WbRobRetained.
Theorem fixed init env s j t m :
 DutTrace.legal init env s (S j) -> let i:=Slots.slot (env(S j)) in
 GprOrigin.source s j i<>0 -> FrontRetired.route env s j i ->
 WbRobNonzero.allocated_lane s j (RobPhysical.index (cycle s j) i) t m ->
 StqWrite.cut (WbRobOrdinary.packet s t m) 0 1=0.
Proof.
 intros L i N R A.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I.
 destruct (PipelineImmediatePcOrigin.origin _ _ _ _ _ _ _ K I N R A)
    as (F&O&a&h&T&Ha&W).
 pose proof (proj1 (proj1 A)) as Birth. pose proof (proj1 (proj1 (proj2 A))) as M.
 pose proof (prefix _ _ _ _ t K ltac:(lia)) as Lt.
 destruct (PipelineTimes.dispatch _ _ _ _ _ Lt T) as (Y&_&Run&b&B&Take&_&Held).
 destruct (hold _ _ _ _ b m Lt M ltac:(lia) ltac:(intros p P;split;[apply Run|apply Held];lia)) as [D X].
 pose proof (prefix _ _ _ _ b Lt ltac:(lia)) as Lb.
 change (width (fst(s t)) m=0).
 rewrite D,(sampled _ _ _ _ _ Lb M (Run b ltac:(lia)) Take),<-X.
 change (PclenRead.lane_bit (PclenRead.row (fst(s b)) (MatchExtract.cut (word (cycle s t) (MatchDecodeBus.in_key m)) 118 6))
    (MatchExtract.cut (word (cycle s t) (MatchDecodeBus.in_key m)) 115 3)=0).
 rewrite F,O.
 destruct (Stq.on_trace _ _ _ _ K) as [d [H U]].
 destruct (PclenRead.read _ _ _ H U I) as (Q&_&J).
 destruct (FrontTranslation.known _ _ _ _ L (FrontRetired.initialized _ _ _ _ i K R)) as [u E].
 pose proof (PclenShared.fixed _ _ _ _ i u K I E) as Zero.
 rewrite J in Zero.
 assert (V:MatchFtqOrigin.last_write s b (ftq (cycle s j) i) h).
 { destruct W as [Z [Hit Keep]]. split;[lia|]. split;[exact Hit|]. intros p P. apply Keep;lia. }
 assert (Same:PclenRead.row (fst(s b)) (ftq (cycle s j) i)=PclenRead.row (fst(s j)) (ftq (cycle s j) i)).
 { exact (eq_trans (PclenOrigin.latest_row _ _ _ _ _ _ Lb Q V) (eq_sym (PclenOrigin.latest_row _ _ _ _ _ _ K Q W))). }
 rewrite Same. exact Zero.
Qed.
End PipelineLinkWidth.
