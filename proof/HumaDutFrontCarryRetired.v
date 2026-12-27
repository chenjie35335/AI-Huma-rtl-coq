From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

Import Bus.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutMatchSource HumaDutMatchFront.
From Huma Require Import HumaDutWbRobRetained HumaDutFrontPacket.
From Huma Require Import HumaDutMatchRobPath HumaDutMatchReplay HumaDutMatchFtqRead
 HumaDutFrontSweep HumaDutNpcDeepJalIbQueue.
From Huma Require Import HumaDutPipelineRetired HumaDutNpcDeepJalIbAgeOrigin.

From Huma Require Import HumaDutRobDoneHistory HumaDutMatchRead.
From Huma Require Import HumaDutSharedIssue HumaDutPriority HumaDutGprOriginLink
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutRobDoneCursor.

From Huma Require Import HumaDutNpcDeepJalIbAgeGeneration.

From Huma Require Import HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutGprOriginCommit.
From Huma Require Import HumaDutFrontRetired HumaDutFrontContext HumaDutFrontCarry
 HumaDutFrontCarryValid HumaDutNpcDeepJalIbAgeTail HumaDutNpcDeepJalIbAgeLive
 HumaDutNpcDeepLifeWindow HumaDutStqFastTypeQBSpan HumaDutPipeline HumaDutFrontWalk
 HumaDutMatchSource.
Module FrontCarryRetired.
Import MatchFront FrontContext.
Lemma preserved init env s j i a m h q :
 DutTrace.legal init env s j ->
 MatchRobPath.retired env s j i=Some (a,m) ->
 RobHistory.sourced env s j (Z.to_nat (MatchRead.robid (cycle s j) i)) ->
 NpcDeepJalIbQueue.origin s a m=Some (h,q) ->
 context (cycle s j)=context (cycle s h).
Proof.
 intros L R Source O.
 destruct (PipelineRetired.generation _ _ _ _ _ _ _ L R Source) as (t&G&X).
 pose proof (proj1 (proj1 G)) as J.
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as T.
 pose proof (proj1 (proj2 G)) as M.
 destruct (NpcDeepJalIbAgeOrigin.available _ _ _ _ _ _ T M X) as (b&l&Y&[A F]).
 rewrite O in Y. injection Y as <- <-.
 pose proof (StqFastTypeQBSpan.dispatch_safe _ _ _ _ _ _ T ltac:(lia) M X) as Safe.
 pose proof (proj2 (MatchRobPath.bounds _ _ _ _ _ _ R)) as Time.
 refine (Pipeline.stable eq (@eq_refl _) (@eq_trans _) (DutTrace.legal init env s)
   (fun v=>context (cycle s v)) (NpcDeepLifeWindow.running env s)
   (DutEdge.previous _ _ _) (FrontCarry.advance init env s) h j L ltac:(lia) _).
 intros v V.
 destruct (Nat.lt_ge_cases v a) as [I|I].
 - specialize (F v ltac:(lia)). unfold NpcDeepJalIbAgeLive.running in F.
   apply andb_true_iff in F as [P C]. apply negb_true_iff in C.
   destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ v L ltac:(lia))) as [d H].
   exact (conj P (proj1 (NpcDeepJalIbAgeTail.normal _ _ H C))).
 - destruct (Nat.lt_ge_cases v (S t)) as [B|B].
   + destruct (Safe v ltac:(lia)) as [P [C _]]. exact (conj P C).
   + exact (NpcDeepJalIbAgeGeneration.running _ _ _ _ _ (proj1 G) v ltac:(lia)).
Qed.
Theorem issued init env s j :
 DutTrace.legal init env s (S j) -> let i:=Slots.slot (env (S j)) in
 Priority.event (env j) (env (S j)) (cycle s j) i ->
 StqFastTypeQNoA.rv32im s j ->
 context (FrontWalk.issued env s j)=context (cycle s j).
Proof.
 intros L i E N. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (FrontRetired.history _ _ _ _ P N) as H.
 destruct (FrontRetired.active _ _ _ _ L E H) as (a&m&h&q&R&(V&Q&D)&O&B&U).
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I.
 pose proof (RobHistory.event_source _ _ _ _ _ L E (SharedIssue.redirects _ _ _ _ P (or_intror H)) i ltac:(lia)) as S0.
 assert (Source:RobHistory.sourced env s j (Z.to_nat (MatchRead.robid (cycle s j) i))).
 { destruct j as [|j];[destruct S0 as (b&[Z _]&_);lia|].
   unfold cycle. rewrite (GprOriginLink.row_id _ _ _ _ _ P I),
     (GprOriginCommit.occupied _ _ _ _ (RobPhysical.index (fst (s (S j))) i) P
       (proj1 (RobPort.coordinates _ _ (RobCursor.on_trace _ _ _ _ P) I)) S0),Nat2Z.id. exact S0. }
 pose proof (preserved _ _ _ _ _ _ _ _ _ P R Source O) as Ctx.
 destruct (MatchRobPath.bounds _ _ _ _ _ _ R) as [M T].
 destruct (FrontRetired.select _ _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ a P ltac:(lia)) M O V)
   as (l&Y&Range&Live&W&C).
 rewrite C in Q. change (word (cycle s h) 255825=MatchFtqRead.ftq (cycle s j) i) in Q.
 assert (Known:FrontSweep.known s j (MatchFtqRead.ftq (cycle s j) i)).
 { exists h. split;[lia|rewrite <-Q;exact W]. }
 destruct (FrontPacket.origin _ _ _ _ _ P Known) as (b&k&t&p&[K [_ [_ [[J [X Z]] [Alloc [Sent _]]]]]]).
 assert (b=h).
 { rewrite <-Q in X,Z. destruct (Nat.lt_trichotomy b h) as [A|[A|A]];auto.
   - specialize (Z h ltac:(lia)). unfold cycle,MatchReplay.at_cycle in *. congruence.
   - specialize (U b ltac:(lia)). unfold cycle,MatchReplay.at_cycle in *. congruence. }
 subst b. unfold FrontWalk.issued,MatchSource.provenance_at. fold i.
 rewrite Sent,Ctx. symmetry.
 exact (FrontCarryValid.sent _ _ _ h k l (WbRobRetained.prefix _ _ _ _ h P ltac:(lia)) ltac:(lia) Range Alloc Live).
Qed.
End FrontCarryRetired.
