From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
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
From Huma Require Import HumaDutPipelineAdjacentRestart HumaDutCacheFlush HumaDutReadTree
 HumaDutPtabCount HumaDutFrontCount HumaDutIqCount HumaDutFrontFlow HumaDutWbRobEnqueue
 HumaDutNpcDeepJalIbAgeGeneration HumaDutRobFlags HumaDutResult.
From Huma Require Import HumaDutPipelineAdjacentReset HumaDutFrontStage HumaDutFrontCountEdge
 HumaDutFrontCarryValid HumaDutMatchHold HumaDutNpcDeepJalIqFirst HumaDutNpcDeepJalIqTruncate
 HumaDutPipelineFrontAdjacentQueue HumaDutPipelineFrontAdjacentHold.
Module PipelineAdjacentConsume.
Import MatchFtqRead WbRobRetained MatchDecodeBus ContGate PipelineAdjacentFlow
 NpcDeepJalIbAgeLive PipelineFrontAdjacentQueue.
Lemma monotone s m n:(m<=n)%nat -> issued s m<=issued s n.
Proof.
 intro B. induction B as [|n B IH];[lia|].
 change (issued s m<=issued s n+Z.b2z (IqCount.take (cycle s n))).
 destruct (IqCount.take _);cbn [Z.b2z];lia.
Qed.
Lemma empty init env s x:
 DutTrace.legal init env s (S x) -> FrontCount.clear (cycle s x)=true ->
 issued s (S x)-FrontCount.size (cycle s (S x))=issued s x.
Proof.
 intros L C. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (pins d (cycle s x) H) as (_&_&P&N). specialize (N C).
 pose proof (proj1 (FrontCountEdge.transition _ _ _ _ L)) as B.
 change (FrontCount.size (cycle s (S x))=if powered (env x) then FrontCount.count (cycle s x) else 0) in B.
 unfold FrontCount.count,FrontCount.take in B. rewrite C,P,N in B.
 rewrite !andb_false_r,!andb_false_l in B. rewrite B. cbn [issued]. rewrite N.
 destruct (powered _);change (issued s x+0-0=issued s x);lia.
Qed.
Theorem first init env s j i x:
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j -> (i<7)%nat ->
 let st:=cycle s j in rst st=true -> active st (S i)=true -> redirect s j i=Some x ->
 FrontCount.clear (cycle s (S x))=true /\ PtabCount.clear (cycle s (S x))=true /\
 exists h k t p,FrontPacket.path env s j (ftq st (S i)) h k t p /\
 (S x<k)%nat /\ IqCount.take (cycle s k)=true /\
 (forall y,(x<=y<=k)%nat -> powered (env y)=true) /\
 (forall y,(S x<=y<k)%nat -> IqCount.take (cycle s y)=false) /\
 (forall y,(S x<y<=k)%nat -> PtabCount.clear (cycle s y)=false).
Proof.
 intros L N I st R A U.
 destruct (PipelineAdjacentRestart.first _ _ _ _ i x L N I R A U)
   as (C&_&h&k&t&p&Path&X&Push&Run&No).
 pose proof Path as (T&K&Pos&Last&Sent&Trace&Src&Pt).
 pose proof (PipelineAdjacentReset.power _ _ _ _ i x L N I R A U ltac:(lia)) as Power.
 pose proof (prefix _ _ _ _ (S x) L ltac:(lia)) as LX.
 pose proof (eq_trans (PipelineAdjacentReset.recovery _ _ _ _ LX Power) C) as F.
 split;[exact F|]. split.
 { destruct (Frame.at_edge _ _ _ _ LX) as [d H].
   rewrite (CacheFlush.clear _ (cycle s (S x)) H). unfold FrontCount.clear in F. now rewrite F. }
 exists h,k,t,p. split;[exact Path|].
 assert (Y:forall v,(x<=v<=h)%nat -> powered (env v)=true).
 { intros v V. destruct (Nat.eq_dec v x) as [->|E];[exact Power|].
   exact (proj1 (proj1 (andb_true_iff _ _) (proj1 (Run v ltac:(lia))))). }
 assert (G:forall v,(S x<v<=h)%nat -> FrontCount.clear (cycle s v)=false).
 { intros [|v] V;[lia|].
   rewrite (PipelineAdjacentReset.recovery _ _ _ _ (prefix _ _ _ _ (S v) L ltac:(lia)) (Y v ltac:(lia))).
   exact (proj1 (negb_true_iff _) (proj2 (proj1 (andb_true_iff _ _) (proj1 (Run v ltac:(lia)))))). }
 destruct (FrontStage.locate _ _ _ _ Sent) as (a&W).
 pose proof W as (J&Ready&Tr&Stall).
 pose proof (MatchFront.bound _ _ _ Tr) as Ka.
 pose proof (prefix _ _ _ _ a L ltac:(lia)) as LA.
 assert (E:emit (cycle s a)=true).
 { unfold NpcDeepJalIbAgePush.push in Push. destruct (flag _ _) in Push;[|lia].
   destruct (RobEnqueue.onto (NpcDeepJalIbRank.on (cycle s h)) 8 0 ltac:(unfold NpcDeepJalIbRank.count in Push;lia))
     as (l&B&On&_).
   pose proof (NpcDeepJalIqFirst.fresh_at _ _ _ _ _ _ (Z.of_nat l) (prefix _ _ _ _ h L ltac:(lia)) ltac:(lia) W On) as Fresh.
   destruct (Frame.at_edge _ _ _ _ LA) as [d H].
   exact (proj1 (NpcDeepJalIqTruncate.delivered_bit d (cycle s a) H (Z.of_nat l) ltac:(lia) Fresh)). }
 assert (XA:(S x<a)%nat).
 { destruct (Nat.lt_ge_cases (S x) a) as [Alt|Alt];[assumption|].
   destruct (Nat.eq_dec a (S x)) as [->|Z].
   - destruct (Frame.at_edge _ _ _ _ LX) as [d H]. rewrite (proj2 (granted _ (cycle s (S x)) H E)) in F. discriminate.
   - destruct (Frame.at_edge _ _ _ _ LX) as [d H]. rewrite (FrontCarryValid.held _ (cycle s (S x)) H (proj2 (Stall x ltac:(lia)))) in F. discriminate. }
 destruct (emitted _ _ _ _ LA ltac:(lia) E) as (u&Tr'&_&Take&Stable&Count).
 rewrite Tr in Tr'. injection Tr' as <-.
 assert (XK:(S x<k)%nat).
 { destruct (Nat.lt_ge_cases (S x) k);[assumption|].
   rewrite (proj2 (Stable (S x) ltac:(lia))) in F. discriminate. }
 split;[exact XK|]. split;[exact Take|]. split;[intros y V;apply Y;lia|].
 assert (B:forall b,(S(S x)<=b<=a)%nat ->
   issued s b-FrontCount.size (cycle s b)=issued s (S x)).
 { intros b [Lo Hi]. induction Lo as [|v Lo IH].
   - exact (empty _ _ _ _ (prefix _ _ _ _ (S(S x)) L ltac:(lia)) F).
   - specialize (IH ltac:(lia)).
     rewrite (balance _ _ _ _ (prefix _ _ _ _ (S v) L ltac:(lia)) ltac:(lia) (Y v ltac:(lia)) (G v ltac:(lia))),IH.
     destruct (emit (cycle s v)) eqn:Ev;[|cbn [Z.b2z];lia].
     rewrite (PipelineFrontAdjacentHold.blocked _ _ _ v a LA ltac:(lia) Ev
       ltac:(intros z Z;exact (proj1 (Run z ltac:(lia)))) ltac:(intros z Z;apply No;lia)) in Ready.
     discriminate. }
 specialize (B a ltac:(lia)).
 assert (Quiet:forall y,(S x<=y<k)%nat -> IqCount.take (cycle s y)=false).
 { intros y V. pose proof (monotone s (S x) y ltac:(lia)).
   pose proof (monotone s (S y) k ltac:(lia)) as Q.
   change (issued s y+Z.b2z (IqCount.take (cycle s y))<=issued s k) in Q.
   destruct (IqCount.take (cycle s y));[cbn [Z.b2z] in Q;lia|reflexivity]. }
 split;[exact Quiet|]. intros [|y] V;[lia|].
 rewrite (PipelineAdjacentReset.quiet _ _ _ _ (prefix _ _ _ _ (S y) L ltac:(lia)) (Quiet y ltac:(lia))).
 apply G;lia.
Qed.
End PipelineAdjacentConsume.
