From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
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
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutLoadCore HumaDutStqWrite.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained HumaDutRobDoneEnqueue HumaDutMatchDecodeBus.

From Huma Require Import HumaDutMatchPipeEdge.

Import MatchDecodeBus.

Import MatchPipeEdge.

From Huma Require Import HumaDutRobDonePhysical HumaDutRobDoneOccupancy HumaDutRobDoneProgress.

From Huma Require Import HumaDutNpcDeepJalIbAgeMark HumaDutNpcDeepJalIbAgePrefix
 HumaDutRobDoneCapacity HumaDutNpcDeepLifeWindow HumaDutRobDoneOrigin.

From Huma Require Import HumaDutNpcDeepJalIbAgeKeep HumaDutRobDoneBase.
From Huma Require Import HumaDutPipelineLastFlow HumaDutPipelineLastMux HumaDutPipelineReplay
 HumaDutNpcDeepLifeAllocate HumaDutNpcDeepJalIbAgeMark HumaDutNpcDeepJalIbAgeKeep
 HumaDutWbRobEnqueue.
Module PipelineLastRob.
Import NpcDeepJalIbAgePrefix PipelineLastFlow MatchDecodeBus.
Lemma replay init env s j m a : DutTrace.legal init env s j -> (m<8)%nat ->
 MatchPipeEdge.rename_time env s (S j)=Some a ->
 wb Last (fst(s j)) m=StqWrite.cut (word (fst(s a)) (queue_key m)) 0 1.
Proof.
 intros L I A.
 pose (d:=fun k=>db Last (fst(s k)) m).
 pose (r:=fun k=>wb Last (fst(s k)) m).
 pose (p:=fun k=>StqWrite.cut (word (fst(s k)) (queue_key m)) 0 1).
 assert (D:forall k,(k<j)%nat -> d (S k)=
   if powered (env k) then if take_decode (fst(s k)) then p k else d k else 0).
 { intros k K. exact (latchD _ _ _ _ m Last (WbRobRetained.prefix _ _ _ _ (S k) L K) I). }
 assert (R:forall k,(k<=j)%nat -> r k=
   if powered (env k) then if take_rename (fst(s k)) then d k else r (Nat.pred k) else 0).
 { intros k K. pose proof (WbRobRetained.prefix _ _ _ _ k L K) as T.
   unfold r. rewrite (dispatch _ _ _ _ _ _ T I). destruct k as [|k].
   - rewrite (MatchPipeEdge.begin_reset _ _ _ _ L). reflexivity.
   - rewrite (latchR _ _ _ _ _ _ T I). reflexivity. }
 pose proof (PipelineReplay.both 0 init env s p d r j L D R) as B.
 rewrite A in B. exact B.
Qed.
Definition pos st m:=(Z.to_nat (Done.count st-RobOccupancy.used st)+Z.to_nat (RobEnqueue.rank st m))%nat.
Theorem appended init env s j m a :
 DutTrace.legal init env s (S(S j)) -> NpcDeepLifeWindow.running env s (S j) ->
 RobEnqueue.active (fst(s(S j))) m -> MatchPipeEdge.rename_time env s (S j)=Some a ->
 last (fst(s(S(S j)))) (pos (fst(s(S j))) m)=true ->
 StqWrite.cut (word (fst(s a)) (queue_key m)) 0 1=1.
Proof.
 intros L R E A Y.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (Frame.at_edge _ _ _ _ L) as [e G].
 destruct (NpcDeepLifeWindow.next _ _ _ _ L R) as (B&C&M&_).
 unfold RobCapacity.valid in B. unfold RobCapacity.bounded in C.
 destruct (RobEnqueue.position _ _ H m E) as [U W].
 set (n:=RobPhysical.index (fst(s(S(S j)))) (pos (fst(s(S j))) m)).
 assert (N:(n<128)%nat).
 { apply Nat2Z.inj_lt. unfold n. rewrite RobProgress.index.
   exact (proj2 (Z.mod_pos_bound _ 128 ltac:(lia))). }
 assert (T:WbRobEnqueue.targets (fst(s(S j))) n m).
 { split;[exact E|]. unfold n. rewrite RobProgress.index,(RobOrigin.move _ _ _ M),W.
   unfold RobEnqueue.target,pos. rewrite Nat2Z.inj_add,!Z2Nat.id by lia. f_equal. lia. }
 destruct (WbRobEnqueue.selected _ _ _ _ H N T) as [F Q].
 change (NpcDeepJalIbAgeKeep.end_flag (fst(s(S(S j)))) n=true) in Y.
 rewrite (NpcDeepJalIbAgeKeep.read _ _ _ G N),(NpcDeepJalIbAgeMark.sample _ _ _ _ _ L N),F in Y.
 assert (Run:flag (fst(s(S j))) PhysicalGuard.running=true)
  by exact (NpcDeepLifeAllocate.enabled _ _ _ _ P R).
 rewrite Run,(PipelineLastMux.incoming_tag _ _ _ _ _ P N),Q in Y.
 apply Z.eqb_eq in Y.
 rewrite <- (replay _ _ _ _ _ _ (DutEdge.previous _ _ _ _ P) (proj1 E) A). exact Y.
Qed.
End PipelineLastRob.
