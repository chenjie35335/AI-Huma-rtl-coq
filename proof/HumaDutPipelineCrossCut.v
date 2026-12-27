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
Module PipelineCrossCut.
Import StqFastTypeQRing StqFastTypeQRAge StqFastTypeQBBirth RobEnqueue RobCapacity NpcDeepTagOrder
 StqFastTypeQBNoKill StqFastTypeQBOrder LoadLogic MatchDecodeBus Bus.
Definition gap env (s:nat->IFF) t v := safe env s t v /\
 forall y,(t<=y<v)%nat -> RobOccupancy.incoming (fst(s y))=0.
Definition relation env (s:nat->IFF) q r a b t m :=
 (a=t /\ (b<m)%nat /\ rank (fst(s a)) m=rank (fst(s a)) b+1) \/
 (rank (fst(s t)) m=0 /\ exists c,(a<c<=t)%nat /\ (c<=q)%nat /\
  age (fst(s c)) r+1=Done.count (fst(s c)) /\ gap env s c t).
Lemma end_of_window init env s j t i v:
 DutTrace.legal init env s j -> ContLast.latest s j t i -> word (fst(s t)) 89879=0 ->
 (0<t<=v)%nat -> (v<j)%nat ->
 Done.count (fst(s v))=RobOccupancy.used (fst(s v)) ->
 Done.count (fst(s t))=RobOccupancy.used (fst(s t)) /\ gap env s t v.
Proof.
 intros L Last Z. induction v as [|v IH];intros A V E;[lia|].
 destruct (Nat.eq_dec t (S v)) as [->|D].
 { split;[exact E|]. split;[unfold safe|];intros;lia. }
 assert (K:DutTrace.signal (env v) reset_n_id 1 1 /\ flag (fst(s v)) 89879=false).
 { destruct (Nat.eq_dec t v) as [<-|W].
   - destruct (ContGate.context _ _ _ _ (WbRobRetained.prefix _ _ _ _ t L ltac:(lia))) as (d&_&_&R).
     rewrite (proj1 (proj2 Last)) in R. split;[exact R|]. unfold flag. now rewrite Z.
   - destruct (PipelineLastIdle.interval _ _ _ _ _ _ L Last v ltac:(lia)) as (R&F&_). auto. }
 destruct K as [R F]. rewrite (proj2 (proj2 (PipelineLastIdle.interval _ _ _ _ _ _ L Last (S v) ltac:(lia)))) in E.
 pose proof (WbRobRetained.prefix _ _ _ _ (S v) L ltac:(lia)) as Q.
 pose proof (DutEdge.previous _ _ _ _ Q) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 assert (U:valid (fst(s v)) /\ bounded (fst(s v))).
 { destruct v;[lia|exact (RobCapacity.on_trace _ _ _ _ P)]. }
 destruct U as [U B].
 pose proof (RobOccupancy.on_trace _ _ _ _ true Q R) as X.
 rewrite E,(proj1 (RobCapacity.step d _ H U)) in X.
 unfold next_count in X. rewrite F in X.
 destruct (flag (fst(s v)) 57664) eqn:Y.
 { pose proof (RobRoom.branch d _ H). lia. }
 unfold bounded in B.
 assert (W:flag (fst(s v)) 236994=false).
 { destruct (flag (fst(s v)) 236994) eqn:G;[|reflexivity].
   rewrite (proj1 (StqFastTypeQRRepair.repair _ _ H G F)) in Y. discriminate. }
 destruct (IH ltac:(lia) ltac:(lia) ltac:(lia)) as [E0 [T J]].
 split;[exact E0|]. split.
 - intros k I. destruct (Nat.eq_dec k v) as [->|M];[exact (conj (PipelineAdjacentRepair.normal _ R) (conj F W))|apply T;lia].
 - intros k I. destruct (Nat.eq_dec k v) as [->|M];[lia|apply J;lia].
Qed.
Theorem pair init env s j t i:
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j ->
 ContGate.rst (fst(s j))=true -> ContGate.active (fst(s j)) O=true ->
 ContLast.latest s j t i -> word (fst(s t)) 89879=0 ->
 let r:=RobPhysical.index (fst(s t)) i in let n:=RobPhysical.index (fst(s j)) O in
 exists a m b l,WbRobGeneration.origin env s t r a m /\ WbRobGeneration.origin env s j n b l /\
 relation env s t r (S a) m (S b) l.
Proof.
 intros L N R A Last Z r n.
 destruct (PipelineCrossRob.pair _ _ _ _ _ _ L N R A Last) as (a&m&b&l&B&C&Y).
 exists a,m,b,l. split;[exact B|]. split;[exact C|].
 destruct Y as [[V [[U [J D]] |[U [J D]]]]|[V [J D]]].
 - left;auto.
 - right. split;[exact J|]. exists (S b). split;[lia|]. split;[lia|]. split;[exact D|]. split;[unfold safe|];intros;lia.
 - right. split;[exact J|]. exists t.
   pose proof (proj1 (proj1 B)) as X. pose proof (proj1 (proj1 C)) as Y.
   split;[lia|]. split;[lia|].
   destruct (end_of_window _ _ _ _ _ _ (S b) L Last Z ltac:(lia) Y D) as [Count G].
   split;[|exact G].
   pose proof (WbRobRetained.prefix _ _ _ _ t L (Nat.lt_le_incl _ _ (proj1 Last))) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [d H].
   pose proof (proj1 (proj2 (PipelineCrossRob.active _ _ _ _ i P ltac:(intros x k K;apply N;lia)
    (proj1 (proj2 Last)) (proj1 (proj2 (proj1 (proj2 (proj2 Last)))))))) as T.
   unfold r. rewrite T,Count,(PipelineCrossRob.number _ _ i H (proj1 (proj2 (proj2 Last)))). reflexivity.
Qed.
End PipelineCrossCut.
