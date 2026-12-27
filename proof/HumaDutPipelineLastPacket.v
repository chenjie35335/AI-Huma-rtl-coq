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

From Huma Require Import HumaDutPc.
Import Bus.

From Huma Require Import HumaDutMatchFtqLogic.

Import MatchFtqBus.

From Huma Require Import HumaDutLoadCore HumaDutStqWrite.
Import LoadLogic.
From Huma Require Import HumaDutExMulMask.

From Huma Require Import HumaDutMatchFront HumaDutWbRobRetained HumaDutRobDoneEnqueue.
Import MatchFront.

From Huma Require Import HumaDutMatchPipeEdge.
Import ExMulMask.
From Huma Require Import HumaDutNpcDeepJalIbEntry.
Import NpcDeepJalIbEntry.
From Huma Require Import HumaDutNpcDeepJalIbMux.
Import NpcDeepJalIbMux.
From Huma Require Import HumaDutNpcDeepJalIbTable HumaDutNpcDeepJalIbSelected.
Import NpcDeepJalIbTable NpcDeepJalIbSelected.

From Huma Require Import HumaDutNpcDeepJalIbQueue.
Import NpcDeepJalIbQueue MatchPipeEdge.

From Huma Require Import HumaDutNpcDeepJalIbRank.
Import NpcDeepJalIbRank.
From Huma Require Import HumaDutNpcDeepJalIbCompare.
Import NpcDeepJalIbCompare.
From Huma Require Import HumaDutPipelineLastRob HumaDutPipelineLastIb HumaDutPipelineLastRank
 HumaDutNpcDeepJalIbUnique HumaDutNpcDeepJalIbAgePush HumaDutNpcDeepJalIbEntry HumaDutPipelineTimes HumaDutNpcDeepLifeWindow HumaDutNpcDeepJalIbAgePrefix HumaDutRobDoneEnqueue HumaDutWbRobRetained.
From Huma Require Import HumaDutMatchFtqOrigin HumaDutFrontRetired HumaDutPipelineValid HumaDutMatchDecodeBus
 HumaDutMatchRobPath HumaDutMatchFtqRead HumaDutMatchFtqEdge HumaDutNpcDeepJalIbOrigin
 HumaDutNpcDeepJalIbAgeLive HumaDutNpcDeepJalIbAgeOrigin HumaDutNpcDeepJalIbAgeNext
 HumaDutNpcDeepJalIbAgeDepth HumaDutRobDoneTally.
From Huma Require Import HumaDutPipelineAdjacentLane HumaDutPipelineAdjacentRank HumaDutPipelineAdjacentOrigin
 HumaDutPipelineAdjacentRob HumaDutPipelineRetired HumaDutStqFastTypeQBSpan HumaDutStqFastTypeQBOrder
 HumaDutStqFastTypeQBDispatchOrder HumaDutStqFastTypeQBNoKill HumaDutStqFastTypeQNoA
 HumaDutNpcDeepJalIbAgePop HumaDutNpcDeepJalIbAgeTail HumaDutContNextGate.
From Huma Require Import HumaDutPipelineAdjacentRepair HumaDutStqFastTypeQBTime HumaDutStqFastTypeQBPack.

From Huma Require Import HumaDutPipelineAdjacentCursor HumaDutPipelineAdjacentNeighbor HumaDutPipelineAdjacentSeam HumaDutPipelineAdjacentPosition
 HumaDutPipelineAdjacentPredecessor HumaDutPipelineAdjacentBoundary HumaDutStqFastTypeQBBirth
 HumaDutRobDonePhysical HumaDutWbRobGeneration HumaDutCsrIrq HumaDutReadRoute.
From Huma Require Import HumaDutPipelineAdjacentSpan HumaDutPipelineAdjacentFlow HumaDutPipelineAdjacentHit
 HumaDutPipelineAdjacentMiss HumaDutPipelineAdjacentCorrection HumaDutPipelineAdjacentCleared
 HumaDutPipelineAdjacentPredict HumaDutNpcDeepRecord HumaDutNpcNextOrigin HumaDutNpc
 HumaDutFrontPacket HumaDutNpcDeepJalIbAgeGate HumaDutNpcDeepJalIbAgeCapacity
 HumaDutNpcDeepJalIbAgeLaunch HumaDutNpcDeepJalIbEdge HumaDutEdge.
From Huma Require Import HumaDutPipelineLastEmpty HumaDutPipelineLastIdle HumaDutContLast
 HumaDutPipelineAdjacentRestart HumaDutPipelineAdjacentHistory HumaDutCsrPathIqOrdered
 HumaDutSharedIssue HumaDutRobDoneHistory HumaDutRobDoneSpan HumaDutRobDoneOccupancy.
Module PipelineLastPacket.
Import NpcDeepJalIbAgeLive NpcDeepJalIbAgeNext NpcDeepJalIbAgeDepth NpcDeepJalIbAgePush
 NpcDeepJalIbAgePop NpcDeepJalIbAgeCapacity MatchFtqRead PipelineAdjacentPosition
 WbRobRetained ContGate.
Theorem first init env s j x i:
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j ->
 let st:=cycle s j in rst st=true -> active st O=true -> ContLast.latest s j x i ->
 word (cycle s x) 89879<>0 ->
 lane st O=0 /\ MatchDecodeBus.powered (env x)=true /\ clear (cycle s x)=true /\
 exists h k t p,FrontPacket.path env s j (ftq st O) h k t p /\
 (x<h)%nat /\ 0<push (cycle s h) /\
 (forall v,(x<v<=h)%nat -> running env s v=true /\ size (cycle s v)=0) /\
 (forall v,(x<v<h)%nat -> push (cycle s v)=0).
Proof.
 intros L N st R A LastT Flush.
 pose proof (proj1 LastT) as Jx.
 pose proof (prefix _ _ _ _ x L ltac:(lia)) as LX.
 destruct (ContGate.context _ _ _ _ LX) as (dx&Hx&_&Rx).
 rewrite (proj1 (proj2 LastT)) in Rx.
 assert (F:flag (fst(s x)) 89879=true).
 { pose proof (proj1 (PhysicalPc.get dx (cycle s x) Hx 89879 1 287 110 ltac:(vm_compute;auto))) as G.
   change (0<=word (cycle s x) 89879<2) in G. unfold flag. apply Z.eqb_eq. fold (cycle s x). lia. }
 assert (Clear:clear (cycle s x)=true).
 { destruct (clear _) eqn:C;[reflexivity|].
   rewrite (proj1 (NpcDeepJalIbAgeTail.normal _ _ Hx C)) in F. discriminate. }
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 unfold ContGate.active in A. apply Z.eqb_eq in A.
 pose proof (proj1 (proj2 (RobSpan.spec _ _ H) O) A) as B.
 pose proof (SharedIssue.redirects _ _ _ _ L (or_intror (FrontRetired.history _ _ _ _ L N))) as S0.
 assert (J0:(0<j)%nat) by lia.
 destruct (CsrPathIqOrdered.entry _ _ _ _ O L (conj J0 B)) as [Q0 Age].
 destruct (WbRobGeneration.source _ _ _ _ _ L (RobHistory.resident_source _ _ _ _ _ L J0 S0 Q0)) as (u&n&Q).
 pose proof (PipelineLastIdle.interval _ _ _ _ _ _ L LastT) as Idle.
 destruct (PipelineLastEmpty.first _ _ _ _ x _ _ _ L Q F Jx Idle Age) as (Dx&Count&Rank).
 destruct (PipelineAdjacentOrigin.from_slot _ _ _ _ L N O _ _ ltac:(lia) Q) as [W (b&Y&E)].
 pose proof (proj1 (proj1 Q)) as T.
 pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ Y) as Rename.
 pose proof (prefix _ _ _ _ (S u) L ltac:(lia)) as L0.
 destruct (PipelineLastEmpty.empty _ _ _ _ x _ _ L0 (proj1 (proj2 Q)) Y Dx F
     ltac:(intros y I;apply Idle;lia) Count Rank) as (X&Run&Eq).
 subst n.
 pose proof (proj2 (proj2 (proj2 (PipelineAdjacentLane.source _ _ _ _ _ _ L0 (proj1 (proj2 Q)) Y)))) as Valid.
 destruct (PipelineAdjacentSeam.chosen_at _ _ _ _ _ _ _ L W E Valid) as (h&Source&J&Tot&Row).
 destruct (PipelineAdjacentPredecessor.earlier _ _ _ _ _ _ _ _ L Source) as ((k&t&p&Path)&Cur&Push&_).
 pose proof (proj1 (proj2 (proj2 (proj2 (proj2 Source))))) as Range.
 split.
 { destruct (Z.eq_dec (lane st O) 0);[assumption|]. exfalso.
   assert (K:PipelineAdjacentHistory.there s b 0 h (lane st O)).
   { split;[exact J|]. split;[lia|]. split;[unfold st in *;lia|]. split;[exact Row|exact Cur]. }
   destruct (PipelineAdjacentSeam.idle _ _ _ x b _ _ (prefix _ _ _ _ b L ltac:(lia))
     X ltac:(intros v V;exact (proj2 (Run v V))) K) as [Bad _].
   congruence. }
 split;[exact (PipelineAdjacentRepair.normal _ Rx)|]. split;[exact Clear|].
   destruct (PipelineAdjacentSpan.birth _ _ _ _ L _ _ _ W E) as (g&[Bound Idle0]&Last).
   assert (Eq:h=g).
   { destruct Path as (_&_&_&(Limit&First&After)&_). destruct Last as (_&Second&After').
     destruct (Nat.lt_trichotomy h g) as [D0|[D0|D0]];[|exact D0|].
     - specialize (After g ltac:(lia)). congruence.
     - specialize (After' h ltac:(lia)). congruence. }
   subst g.
   assert (Later:(x<h)%nat).
   { destruct (Nat.lt_ge_cases x h) as [G|G];[exact G|].
     specialize (Idle0 x ltac:(lia)). unfold running in Idle0. rewrite Clear,andb_false_r in Idle0. discriminate. }
   assert (All:forall v,(x<v<=h)%nat -> size (cycle s v)=0 /\ ((v<h)%nat -> push (cycle s v)=0)).
   { intros v G. exact (PipelineAdjacentRestart.before _ _ _ x b h v (prefix _ _ _ _ b L ltac:(lia)) (conj Later (proj2 J)) Clear Run Row G). }
   exists h,k,t,p. split;[exact Path|]. split;[exact Later|]. split.
   + lia.
   + split.
     * intros v G. split;[|exact (proj1 (All _ G))].
       destruct (Nat.eq_dec v b) as [->|D0];[|exact (proj1 (Run v ltac:(lia)))].
       destruct (StqFastTypeQBSpan.dispatch_safe _ _ _ _ _ _ L0 ltac:(lia) (proj1 (proj2 Q)) Y b ltac:(lia)) as [Power Clean].
       destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ b L ltac:(lia))) as [e Ob].
       unfold running,cycle. rewrite Power,(NpcDeepJalIbAgeLaunch.normal _ _ Ob Clean). reflexivity.
     * intros v G. exact (proj2 (All v ltac:(lia)) (proj2 G)).
Qed.
End PipelineLastPacket.
