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
Module RankBalance.
Import MatchFront FrontOrder FrontRank MatchDecodeBus CacheCount PtabCredit.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF).
Let st:=cycle s.
Definition held j:=IqCount.size (st j)+Z.b2z (pending (st j)).
Lemma step j : DutTrace.legal init env s (S j) -> (0<j)%nat ->
 powered (env j)=true -> PtabCount.clear (st j)=false -> PtabCount.clear (st (S j))=false ->
 held (S j)+IqPops s (S j)-FaPops s (S j)=held j+IqPops s j-FaPops s j.
Proof.
 intros L J A B C. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 assert (K:flag (st j) 158782=false).
 { rewrite (ReadRoute.bit_value _ _ _ _ (CsrIrq.lor d (st j) H 158782 57 319 158743 260320 _ _
    ltac:(vm_compute;reflexivity) (PtabCount.clearing _ _ H) (tap_bit _ _ H 260320 865 1261 ltac:(vm_compute;auto)))).
   apply orb_false_iff. split;[exact B|]. destruct j;[lia|]. exact (CacheFlush.fence _ _ _ _ P B). }
 pose proof (NpcDeepJalFaExact.flow _ _ _ _ L J A (CacheFlush.later _ _ _ _ L A C) K) as F.
 cbv zeta in F. change (Z.b2z (IqCount.push (st j))+Z.b2z (pending (st (S j)))=Z.b2z (FaCount.take (st j))+Z.b2z (pending (st j))) in F.
 pose proof (proj1 (IqCountEdge.transition _ _ _ _ L)) as D. change (IqCount.size (st (S j))=if powered (env j) then IqCount.count (st j) else 0) in D.
 assert (I:0<=IqCount.size (st j)<=15).
 { destruct j;[lia|]. exact (conj (proj1 (proj2 (FrontBalance.sizes _ _ H))) (proj2 (FrontBalance.capacity _ _ _ _ P))). }
 assert (E:Z.b2z (IqCount.take (st j))<=IqCount.size (st j)).
 { destruct (IqCount.take _) eqn:T;cbn [Z.b2z];[|lia].
   unfold IqCount.take in T. rewrite !andb_true_iff,!negb_true_iff,Z.eqb_neq in T. lia. }
 unfold IqCount.count in D. change (IqCount.clear (st j)) with (PtabCount.clear (st j)) in D.
 rewrite A,B in D. pose proof (PtabBound.number (IqCount.push (st j))).
 pose proof (PtabBound.number (IqCount.take (st j))). rewrite Z.mod_small in D by lia.
 unfold held,IqPops,FaPops. cbn [FifoRank.count]. fold st. lia.
Qed.
Theorem interval b j : DutTrace.legal init env s j -> (0<b<=j)%nat ->
 (forall k,(b<=k<j)%nat -> powered (env k)=true /\ PtabCount.clear (st k)=false /\ PtabCount.clear (st (S k))=false) ->
 held j+IqPops s j-FaPops s j=held b+IqPops s b-FaPops s b.
Proof.
 induction j as [|j IH];intros L B C;[lia|]. destruct (Nat.eq_dec b (S j)) as [->|N];[reflexivity|].
 destruct (C j ltac:(lia)) as (A&D&E). rewrite (step j L ltac:(lia) A D E).
 apply IH;[exact (DutEdge.previous _ _ _ _ L)|lia|intros;apply C;lia].
Qed.
Lemma waiting r f : NpcDeepJalFaCache.last s r=Some f ->
 FaPops s r=FaPops s f+1.
Proof.
 induction r as [|r IH];[discriminate|]. cbn [NpcDeepJalFaCache.last].
 change (FaPops s (S r)) with (FaPops s r+Z.b2z (FaCount.take (cycle s r))).
 destruct (FaCount.take _);intro E;[injection E as <-;reflexivity|rewrite (IH E);cbn [Z.b2z];lia].
Qed.
End Trace.
End RankBalance.
