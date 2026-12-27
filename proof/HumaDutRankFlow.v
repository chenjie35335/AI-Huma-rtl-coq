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
Module RankFlow.
Import MatchFront FrontOrder FrontRank MatchDecodeBus CacheCount PtabCredit.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF).
Let st:=cycle s.
Lemma before j q r : WalkIqOrigin.producer s j q=Some r -> (r<j)%nat.
Proof.
 induction j as [|j IH];[discriminate|]. cbn [WalkIqOrigin.producer].
 destruct (WalkIqStep.writes _ _);intro E;[injection E as <-|specialize (IH E)];lia.
Qed.
Lemma iq a r : DutTrace.legal init env s a -> (0<a)%nat -> IqCount.take (st a)=true ->
 WalkIqOrigin.source s a=Some r -> IqPops s a-IqPops s r=IqCount.size (st r).
Proof.
 intros L A T R. destruct (NpcDeepJalFaIqLive.live _ _ _ _ _ L A T R) as (B&C&_).
 destruct a;[lia|].
 destruct (IqEarlier _ _ _ r (S a) r L ltac:(lia) (fun k K=>proj2 (C k K))
   (IqHead _ _ _ _ _ L T R)) as [[_ X]|[Y _]];[|exact Y].
 pose proof (before _ _ _ X). lia.
Qed.
Lemma sync j : DutTrace.legal init env s j -> PtabPops s j=IqPops s j.
Proof.
 induction j as [|j IH];[reflexivity|]. intro L.
 pose proof (DutEdge.previous _ _ _ _ L) as G. destruct (Frame.at_edge _ _ _ _ G) as [d H].
 unfold PtabPops,IqPops in *. cbn [FifoRank.count].
 rewrite (IH G),(PtabFlow.synchronized d (cycle s j) H). reflexivity.
Qed.
Theorem limit a p k : DutTrace.legal init env s a -> (0<p /\ p<k<=a)%nat ->
 (forall j,(k<=j<a)%nat -> PtabCount.clear (st j)=false) ->
 IqCount.take (st a)=true -> PtabFlow.source s a=Some p ->
 IqPops s a-IqPops s k<PtabCount.size (st k).
Proof.
 intros L B C T P.
 rewrite <- (sync a L),<- (sync k (WalkOrigin.prefix _ _ _ _ k L ltac:(lia))).
 destruct a;[lia|].
 destruct (PtabEarlier _ _ _ k (S a) p L ltac:(lia) C (PtabHead _ _ _ _ _ L T P))
  as [[[N M] _]|(_&_&E)];[exact M|lia].
Qed.
End Trace.
End RankFlow.
