From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqView HumaDutMatchFtqLatch
  HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutMatchFtqEdge HumaDutStqPack HumaDutLoadCore.
Import MatchFtq MatchFtqBus MatchFtqMask MatchFtqEdge.
From Huma Require Import HumaDutMatchDiagTrace HumaDutStq.
Import StqPack LoadLogic MatchFtq.
From Huma Require Import HumaDutCsrIrq HumaDutRobDoneGrant HumaDutMatchFront HumaDutMatchF2B HumaDutMatchF2BMask HumaDutMatchF2BRead HumaDutMatchF2BEdge HumaDutMatchHold HumaDutMatchSource.
From Huma Require Import HumaDutIqCount HumaDutIqCountEdge HumaDutMatchDecodeBus.
From Huma Require Import HumaDutFifoHistory HumaDutWalkNextIqStep HumaDutWalkNextIqOrigin HumaDutWalkNextIqRead.
From Huma Require Import HumaDutSlots HumaDutWalkNextBareLive HumaDutReadRoute  HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutWalkNextBareTrace HumaDutWalkNextIqRoute.
From Huma Require Import HumaDutFrontCount HumaDutFrontCountEdge HumaDutMatchPipeEdge.
From Huma Require Import HumaDutPtabCount HumaDutPtabCountEdge HumaDutFrontFlow.
From Huma Require Import HumaDutFifoOrder HumaDutFrontBalance HumaDutPtabBound
 HumaDutPtabFlow HumaDutIqOccupied HumaDutFrontIq HumaDutFrontPacket.
From Huma Require Import HumaDutPipelineOrder HumaDutNpcDeepJalFaLaunch HumaDutNpcDeepJalFifoBase.
From Huma Require Import HumaDutFifoRank HumaDutFaCount HumaDutNpcDeepJalFaLife HumaDutNpcDeepJalFaOrder HumaDutNpcDeepJalFaShape HumaDutNpcDeepJalFaRows HumaDutNpcDeepJalFaPointers HumaDutNpcDeepJalFaOrigin HumaDutFrontOrder.
From Huma Require Import HumaDutFrontRank HumaDutNpcDeepJalFaIqLive HumaDutNpcDeepJalFaCacheLive
  HumaDutNpcDeepJalFaLive HumaDutCacheOrder HumaDutCacheCount HumaDutFetchOrder HumaDutPtabCredit
  HumaDutPtabIssue HumaDutPtabPipeline HumaDutFaFlow HumaDutFaSafe HumaDutCacheFlush.
From Huma Require Import HumaDutNpcDeepJalFaCache HumaDutNpcDeepJalFaBalance HumaDutRankFlow HumaDutNpcDeepJalFaExact HumaDutNpcDeepJalFaPredict.
From Huma Require Import HumaDutRankBalance HumaDutFetchMatch HumaDutPipelineOrder.
Module RankAligned.
Import MatchFront FrontOrder FrontRank MatchDecodeBus CacheCount PtabCredit RankBalance FetchOrder.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF).
Let st:=cycle s.
Lemma rank v a t : DutTrace.legal init env s v -> fetched s v a t ->
 IqPops s a-IqPops s (S(S t))=PtabCount.size (st (S(S t))).
Proof.
 intros L F. destruct (NpcDeepJalFaLive.span _ _ _ _ _ _ L F) as (B&_&G).
 destruct F as (f&(r&(_&p&K&T&R&P)&(J&Q&X))&(D&U&Y)).
 change (NpcDeepJalFaCache.request s r=Some f) in X.
 pose proof (WalkOrigin.prefix _ _ _ _ a L ltac:(lia)) as La.
 pose proof (WalkOrigin.prefix _ _ _ _ f L ltac:(lia)) as Lf.
 pose proof (WalkOrigin.prefix _ _ _ _ r L ltac:(lia)) as Lr.
 pose proof (proj1 (WalkIqOrigin.decode _ _ _ _ _ La R)) as W.
 pose proof (RankFlow.iq _ _ _ _ _ La K T R) as I.
 destruct (NpcDeepJalFaPredict.kept _ _ _ _ _ Lf (proj1 D) U Y) as (N&V&C&D0&H0).
 pose proof (FrontRank.position _ _ _ _ _ Lf (proj1 D) U Y) as A.
 assert (Z:FaPops s r=FaPops s f+Z.b2z (pending (st r)) /\ (f<=r)%nat).
 { unfold NpcDeepJalFaCache.request in X. fold st in X.
   destruct (pending (st r));[|injection X as <-;cbn [Z.b2z];lia].
   split;[exact (RankBalance.waiting _ _ _ X)|].
   pose proof (CacheOrder.saved _ _ _ X). lia. }
 assert (E:held s r+IqPops s r-FaPops s r=held s (S t)+IqPops s (S t)-FaPops s (S t)).
 { apply (interval _ _ _ (S t) r Lr ltac:(lia)). intros [|k] M;[lia|].
   exact (conj (proj1 (G (S k) ltac:(lia))) (conj (proj2 (G k ltac:(lia))) (proj2 (G (S k) ltac:(lia))))). }
 pose proof (WalkOrigin.prefix _ _ _ _ (S t) L ltac:(lia)) as Lt.
 pose proof (WalkOrigin.prefix _ _ _ _ (S(S t)) L ltac:(lia)) as Lp.
 pose proof (NpcDeepJalFaBalance.equal _ _ _ _ Lt C) as M.
 destruct (Frame.at_edge _ _ _ _ Lt) as [d H].
 pose proof (FrontBalance.prediction d (st (S t)) H (PtabBound.maintained _ _ _ _ Lt)
   (proj1 (FrontBalance.maintained _ _ _ _ Lt))) as O.
 pose proof (proj1 (PtabCountEdge.transition _ _ _ _ Lp)) as S0.
 rewrite (proj1 (G (S t) ltac:(lia))) in S0.
 fold st in C,D0,H0. rewrite C,D0,H0 in O. cbn [Z.b2z] in O.
 change (IqPops s (S(S t))) with (IqPops s (S t)+Z.b2z (IqCount.take (st (S t)))).
 unfold held in E. unfold st,cycle in *. lia.
Qed.
Theorem same v a t u : DutTrace.legal init env s v ->
 fetched s v a t -> predicted s v a u -> t=u.
Proof.
 intros L F P. pose proof (FetchMatch.bound _ _ _ _ _ _ _ L F P) as A.
 destruct (Nat.eq_dec t u);[assumption|].
 pose proof (rank v a t L F) as E.
 destruct (NpcDeepJalFaLive.span _ _ _ _ _ _ L F) as (B&_&G).
 destruct P as (p&(_&r&K&T&R&X)&D). unfold PipelineOrder.delay in D.
 assert (C:forall j,(S(S t)<=j<a)%nat -> PtabCount.clear (st j)=false).
 { intros [|j] J;[lia|]. exact (proj2 (G j ltac:(lia))). }
 pose proof (RankFlow.limit _ _ _ a p (S(S t)) (WalkOrigin.prefix _ _ _ _ a L ltac:(lia))
    ltac:(lia) C T X) as U.
 unfold st in E. lia.
Qed.
Theorem pc v x h a r p : DutTrace.legal init env s v ->
 FrontPacket.path env s v x h a r p ->
 word (cycle s r) 160128=NpcDeepJalFifoBase.fetch (cycle s a).
Proof.
 intros L X. destruct (origins _ _ _ _ _ _ _ _ _ L X) as (t&u&F&P&_&_&_&I&J).
 rewrite I,J,(same _ _ _ _ L F P). reflexivity.
Qed.
End Trace.
End RankAligned.
