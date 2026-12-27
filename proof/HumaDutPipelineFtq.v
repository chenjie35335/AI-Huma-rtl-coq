From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutFrontRetired HumaDutFrontLane HumaDutFrontRetirePc
 HumaDutFrontPacket HumaDutWalkNextIqRoute HumaDutWalkNextBareFtq HumaDutMatchFront
 HumaDutMatchDiagJoint HumaDutMatchDiag HumaDutMatchDiagField HumaDutMatchDiagTrace
 HumaDutMatchDiagAll HumaDutMatchDiagLive HumaDutMatchDiagVa HumaDutMatchFtqRead
 HumaDutStq HumaDutStqFastTypeQNoA HumaDutEdge HumaDutSlots HumaDutPriority.
Module PipelineFtq.
Import MatchFront MatchDiagTrace MatchDiagJoint MatchDiagField MatchFtqRead.
Theorem selected_ports init env s j:DutTrace.legal init env s (S j) ->
 StqFastTypeQNoA.rv32im s j ->
 let i:=Slots.slot (env (S j)) in
 Priority.event (env j) (env (S j)) (cycle s j) i ->
 forall n,(n<3)%nat -> DutTrace.guarded (cycle s j) (MatchDiag.report i n).
Proof.
 intros L N i E. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I.
 pose proof (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ P N)) as R. fold i in R.
 destruct (Stq.on_trace _ _ _ _ P) as [d [H U]].
 destruct (MatchFtqRead.read _ _ _ H U I) as [Q [B _]].
 pose proof (FrontPacket.known _ _ _ _ _ P Q (FrontRetired.initialized _ _ _ _ _ P R)) as A.
 destruct (FrontPacket.origin _ _ _ _ _ P A) as (h&k&t&p&X).
 pose proof (FrontRetirePc.address _ _ _ _ _ _ _ _ _ P I X) as D.
 pose proof (proj2 (FrontLane.packet _ _ _ _ _ _ _ _ _ _ P B X)) as V.
 destruct X as (_&_&_&W&Y&_&O&_).
 specialize (V (proj2 (FrontRetired.exact_word _ _ _ _ _ P R) h W)).
 assert (M:WalkIqRoute.route env s j i t).
 { exists h,k. split;[exact W|]. split;[unfold MatchFront.source;rewrite Y;reflexivity|exact O]. }
 destruct (WalkIqRoute.fields _ _ _ _ _ _ P M) as [_ F].
 assert (G:DutTrace.guarded (cycle s j) (MatchDiag.report i 0)).
 { apply (proj2 (MatchDiagJoint.reduction _ _ _ _ i 0 P I ltac:(lia))). intro.
   cbn [checks]. rewrite F. exact V. }
 intros [|[|[|n]]] T;[exact G| |exact (WalkIqRoute.same_line _ _ _ _ _ _ P I M G)|lia].
 apply (proj2 (MatchDiagJoint.reduction _ _ _ _ i 1 P I ltac:(lia))). intro.
 cbn [checks]. unfold pc_for. rewrite F,(proj2 (proj2 (proj2 (WalkFtq.taps _ _ I)))). exact D.
Qed.
End PipelineFtq.
