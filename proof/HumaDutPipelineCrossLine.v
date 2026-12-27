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

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutPc HumaDutLdEnable HumaDutLdTrace
  HumaDutSlotsBank2 HumaDutCapture2 HumaDutStqTrace HumaDutStqProtocol
  HumaDutStqCommit HumaStore HumaDutReadRoute.
Import LoadLogic.
From Huma Require Import HumaDutWalkPorts HumaDutNpcRob.
From Huma Require Import HumaDutNpc HumaDutNpcCert HumaDutNpcTrace
 HumaDutMemoryValid HumaDutReclaim HumaDutSlotsBank0 HumaDutCapture0 HumaDutContNextPrefix.
Import MemoryValid.
From Huma Require Import HumaDutContNextGate.
Import ContGate.
From Huma Require Import HumaDutContNextSame HumaDutMatchSource HumaDutMatchFront
 HumaDutMatchFtqRead HumaDutPclenShared HumaDutMatchDiagJoint HumaDutMatchDiagVa
 HumaDutMatchDiagField HumaDutMatchDiagTrace HumaDutMatchDiagAll HumaDutStq HumaDutEnvironment.
From Huma Require Import HumaDutPipelineExtend HumaDutPipelineLanes
 HumaDutStqFastTypeQNoA HumaDutContAdjacent HumaDutFrontRetired HumaDutFrontPacket
 HumaDutFrontOrigin HumaDutFrontSweep HumaDutMatchFtqEdge HumaDutMatchDiag.
From Huma Require Import HumaDutPipelineAdjacent HumaDutPipelineAdjacentControl
 HumaDutPipelineAdjacentPredict HumaDutNpcDeepRecord HumaDutNpcNextOrigin HumaDutNpcNextBru
 HumaDutRobDoneGrant HumaDutWbRobRetained.
From Huma Require Import HumaDutPipelineAdjacentResolution HumaDutPipelineAdjacentSpan
 HumaDutPipelineAdjacentCursor.
From Huma Require Import HumaDutPipelineAdjacentPacket HumaDutPipelineAdjacentDirection
 HumaDutPipelineFrontDirection HumaDutPipelineAdjacentRank HumaDutNpcDeepJalWriteHistory
 HumaDutNpcDeepJalRead HumaDutMatchFtqOrigin.
From Huma Require Import HumaDutPipelineAdjacentBlock HumaDutPipelineAdjacentSeam HumaDutNpcDeepPorts.
From Huma Require Import HumaDutPipelineAdjacentBase HumaDutPipelineAdjacentHit.
From Huma Require Import HumaDutPipelineAdjacentAcross HumaDutPipelineAdjacentOrigin
 HumaDutNpcDeepJalFifoTrace HumaDutNpcDeepJalIbRank HumaDutNpcDeepJalIbOrigin.
From Huma Require Import HumaDutPipelineAdjacentForecast HumaDutPipelineAdjacentEnd
 HumaDutPipelineAdjacentPlain HumaDutPipelineAdjacentCorrection HumaDutRobDonePhysical.
From Huma Require Import HumaDutPipelineAdjacentFlow HumaDutPipelineFrontSeq.
From Huma Require Import HumaDutPipelineAdjacentFetch HumaDutNpcDeepJalFifoLane
 HumaDutNpcDeepJalFifoBase HumaDutFetchOrder HumaDutFrontOrder HumaDutFaCount
 HumaDutRankAligned HumaDutPipelineOrder HumaDutNpcDeepJalFaLive.
From Huma Require Import HumaDutPipelineAdjacentLaunch HumaDutPipelineFrontFirst
 HumaDutPipelineFrontRefetch HumaDutPipelineAdjacentLaunchGate HumaDutNpcDeepJalFaShape
 HumaDutPipelineAdjacentConsume HumaDutMatchDecodeBus HumaDutIqCount HumaDutPtabCount HumaDutFrontCount.
From Huma Require Import HumaDutPipelineAdjacentRefetch HumaDutPipelineAdjacentSequence
 HumaDutPipelineFrontAdjacent HumaDutPipelineFrontPush HumaDutPipelineFrontBpuOrder
 HumaDutPipelineFrontPrediction HumaDutNpcDeepJalFaLaunch HumaDutPtabFlow.
From Huma Require Import HumaDutFrontIq.
From Huma Require Import HumaDutPipelineClass HumaDutPipelineAdjacent HumaDutPipelineExtend
 HumaDutContNextGate HumaDutNpc HumaDutStqFastTypeQNoA HumaDutPriority HumaDutRobDone HumaDutCsrIrq
 HumaDutLdEnable HumaDutSharedIssue HumaDutFrontRetired HumaDutEdge HumaDutSequential HumaDutNpcDeepVector
 HumaDutSlots HumaDutLoadCore.
From Huma Require Import HumaDutCsrPathTrapHeld HumaDutPipelineCrossControl.
From Huma Require Import HumaDutPipelineCrossTarget HumaDutPipelineAdjacentContinuity
 HumaDutPipelineCrossPacket HumaDutPipelineCrossOrder HumaDutPipelineCrossEnds HumaDutPipelineCrossInterval
 HumaDutPipelineCrossCorrection HumaDutPipelineCrossBoundary HumaDutPipelineLastFlush
 HumaDutPipelineAdjacentBetween HumaDutContLast HumaDutMatchRobPath HumaDutNpcDeepJalIbAgeLive.
From Huma Require Import HumaDutPipelineCrossRefetch HumaDutNpcDeepJalIbAgeNext.
Module PipelineCrossLine.
Import MatchFtqRead MatchFront PipelineAdjacentFlow PipelineAdjacentFetch MatchDecodeBus.
Definition expected st i:=if word st 89879 =? 0 then
 (if Npc.ctl st i then Npc.target st i else (cur st i+4) mod 2^32)
 else word st 158389.
Definition clipped s j t i:=let st:=cycle s t in
 word st 89879=0 /\ lane (cycle s j) O=0 /\ redirect s t i=None /\
 dir st i=false /\ 60<cur st i mod 64.
Section Line.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j t i:nat).
Let st:=cycle s j.
Let old:=cycle s t.
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis R:rst st=true.
Hypothesis A:active st O=true.
Hypothesis T:ContLast.latest s j t i.
Hypothesis Z:word old 89879=0.
Let J:=(proj1 T).
Let I:=proj1 (proj1 (proj2 (proj2 T))).
Let Lt:=WbRobRetained.prefix _ _ _ _ t L (Nat.lt_le_incl _ _ J).
Let Nt:StqFastTypeQNoA.rv32im s t:=ltac:(intros a m V;apply N;lia).
Let B:=PipelineCrossBoundary.pair _ _ _ _ _ _ L N R A T Z.
Variables (h r:nat).
Hypothesis H:MatchFtqOrigin.last_write s t (ftq old i) h.
Hypothesis K:MatchFtqOrigin.last_write s j (ftq st O) r.
Lemma recovered:PipelineCrossOrder.restart env s j t i h r ->
 exists x,redirect s t i=Some x /\ Npc.ctl old i=true /\ word (cycle s x) 158389=Npc.target old i.
Proof.
 intros (a&m&b&x&D&E&X&_&C&Q&U&_).
 destruct (PipelineCrossBoundary.repaired _ _ _ _ _ _ L N R A T Z a m b x D E X C
  ltac:(intros;apply U;assumption)) as (u&n&Y&W).
 destruct (PipelineCrossCorrection.redirect _ _ _ _ i u n x Lt Nt I (proj1 (proj2 T))
   (proj1 (proj2 (proj1 (proj2 (proj2 T))))) Z Y W C Q) as (Ctl&V&M).
 now exists x.
Qed.
Lemma base:h<>r -> lane st O=0 /\ cur st O=NpcDeepJalRead.pc_at st (ftq st O) 0.
Proof.
 intro NE. pose proof (PipelineCrossEnds.first _ _ _ _ _ _ _ _ L J B H K NE) as X.
 split;[exact X|]. destruct (Stq.on_trace _ _ _ _ L) as (d&G&U).
 unfold cur. rewrite (NpcDeepPorts.retiring d st O G U ltac:(lia)).
 change (NpcDeepJalRead.pc_at st (ftq st O) (lane st O)=NpcDeepJalRead.pc_at st (ftq st O) 0).
 fold st in X. now rewrite X.
Qed.
Lemma line k a p x:
 FrontPacket.path env s t (ftq old i) h k a p ->
 lane old i=Z.of_nat x -> (x<8)%nat -> NpcDeepJalIbRank.on (cycle s h) x=true ->
 dir old i=NpcDeepJalWriteHistory.taken (cycle s h) (Z.of_nat x) ->
 NpcDeepJalRead.target old (ftq old i)=word (cycle s k) 277363 ->
 redirect s t i=None -> h<>r ->
 expected old i=NpcDeepJalRead.target old (ftq old i)+tail_offset old i.
Proof.
 intros P X Y V D M U NE.
 assert (W:FrontSweep.known s t (ftq old i)).
 { exists h. pose proof (proj1 P). pose proof (proj1 (proj2 P)). split;[lia|exact (proj1 (proj2 H))]. }
 pose proof (PipelineCrossTarget.expected _ _ _ _ i Lt Nt I (proj1 (proj2 T))
    (proj1 (proj2 (proj1 (proj2 (proj2 T))))) Z W U) as E.
 fold old in E. unfold expected,tail_offset. rewrite Z,Z.eqb_refl,E.
 destruct (dir old i) eqn:G;[now rewrite Z.add_0_r|].
 assert (F:(x<7)%nat -> NpcDeepJalIbRank.on (cycle s h) (S x)=false).
 { intro O0. destruct (PipelineCrossEnds.terminal _ _ _ _ _ _ _ _ L J B H K NE) as [Q|[Q|Q]].
   - fold old in Q. lia.
   - fold old in Q. now rewrite X,Nat2Z.id in Q.
   - destruct (recovered Q) as (u&Q0&_). congruence. }
 pose proof (PipelineFrontSeq.last _ _ _ _ i _ _ _ _ _ Lt I P X Y V F (eq_sym D)) as S0.
 fold old in S0. rewrite M,S0. symmetry.
 destruct (cur old i mod 64<=?60) eqn:G0;[apply Z.add_0_r|].
 exact (PipelineAdjacentFetch.clipped _ (proj1 (Z.leb_gt _ _) G0)).
Qed.
Lemma across k a p x b v q:
 FrontPacket.path env s t (ftq old i) h k a p ->
 lane old i=Z.of_nat x -> (x<8)%nat -> NpcDeepJalIbRank.on (cycle s h) x=true ->
 dir old i=NpcDeepJalWriteHistory.taken (cycle s h) (Z.of_nat x) ->
 NpcDeepJalRead.target old (ftq old i)=word (cycle s k) 277363 ->
 FrontPacket.path env s j (ftq st O) r b v q ->
 (cur st O=expected old i <-> ~clipped s j t i).
Proof.
 intros P X Y V D M Q.
 unfold clipped. fold old st.
 pose proof (PipelineCrossOrder.classify _ _ _ _ _ _ _ _ L J I B H K) as Cases.
 assert (No:forall u,redirect s t i=Some u ->
   (h<u<r)%nat /\ powered (env u)=true /\ NpcDeepJalIbAgeNext.clear (cycle s u)=true).
 { intros u G. exact (PipelineCrossInterval.between _ _ _ _ _ _ _ _ _ L N R A T B H K G). }
 destruct Cases as [[Eq (_&Lane&Pc&G)]|[Gap|[Ord Restart]]].
 - assert (U:redirect s t i=None).
   { destruct (redirect s t i) as [u|] eqn:E;[pose proof (proj1 (No u eq_refl));lia|reflexivity]. }
   assert (W:FrontSweep.known s t (ftq old i)).
   { exists h. pose proof (proj1 P). pose proof (proj1 (proj2 P)). split;[lia|exact (proj1 (proj2 H))]. }
   pose proof (PipelineCrossTarget.expected _ _ _ _ i Lt Nt I (proj1 (proj2 T))
     (proj1 (proj2 (proj1 (proj2 (proj2 T))))) Z W U) as E.
   change (dir old i=false) in G. fold st old in Lane,Pc. fold old in E.
   unfold expected. rewrite Z,Z.eqb_refl,E,G. split;[intros _ (_&L0&_);lia|intro;exact Pc].
 - assert (U:redirect s t i=None).
   { destruct (redirect s t i) as [u|] eqn:E;[|reflexivity].
     destruct (No u eq_refl) as (O0&_&Clear).
     pose proof (proj1 (proj2 Gap) u ltac:(lia)) as G.
     unfold NpcDeepJalIbAgeLive.running in G. rewrite Clear,andb_false_r in G. discriminate. }
   pose proof (proj1 Gap) as Order. destruct (base ltac:(lia)) as [Lane Pc].
   pose proof (PipelineAdjacentContinuity.deliver _ _ _ _ t L (Nat.lt_le_incl _ _ J) O ltac:(lia)
      _ _ _ _ _ _ _ _ _ P Q Gap) as E.
   change (NpcDeepJalRead.pc_at st (ftq st O) 0=word (cycle s k) 277363) in E.
   rewrite (line _ _ _ _ P X Y V D M U ltac:(lia)),Pc,E,<-M.
   split.
   + intro Eq. pose proof (proj1 (PipelineAdjacentContinuity.offset old i) ltac:(lia)). tauto.
   + intro Ok. assert (W:tail_offset old i=0) by (apply (proj2 (PipelineAdjacentContinuity.offset _ _));tauto).
     now rewrite W,Z.add_0_r.
 - destruct (recovered Restart) as (u&U&C&Tgt).
   destruct (No u U) as (Lu&Power&Clr).
   destruct Restart as (z&m&y&w&X0&X1&Time&Range&F&Tag&Run&Idle).
   destruct (PipelineCrossBoundary.repaired _ _ _ _ _ _ L N R A T Z z m y w X0 X1 Time F
    ltac:(intros;apply Run;assumption)) as (a0&m0&Gen&Window).
   pose proof (proj1 (proj2 (PipelineCrossCorrection.redirect _ _ _ _ i a0 m0 w Lt Nt I
      (proj1 (proj2 T)) (proj1 (proj2 (proj1 (proj2 (proj2 T))))) Z Gen Window F Tag))) as W.
   rewrite U in W. injection W as <-.
   pose proof (PipelineCrossRefetch.bound _ _ _ _ _ _ _ _ L N R A Q y O X1) as Ry.
   pose proof (PipelineCrossRefetch.after _ _ _ _ _ _ _ _ _ L N R A Power Clr Q (proj2 Lu)
     ltac:(intros;apply Run;lia) Idle) as E.
   unfold expected. rewrite Z,Z.eqb_refl,C.
   split;[intros _ (_&_&W0&_);congruence|intro].
   exact (eq_trans (proj2 (base ltac:(lia))) (eq_trans E Tgt)).
Qed.
End Line.
Theorem compare init env s j t i:DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j ->
 rst (cycle s j)=true -> active (cycle s j) O=true -> ContLast.latest s j t i ->
 (cur (cycle s j) O=expected (cycle s t) i <-> ~clipped s j t i).
Proof.
 intros L N R A T.
 destruct (Z.eq_dec (word (cycle s t) 89879) 0) as [Z|Z].
 - pose proof (PipelineCrossBoundary.pair _ _ _ _ _ _ L N R A T Z) as B.
   destruct (PipelineCrossPacket.weak _ _ _ _ _ B) as (a&m&b&n&U&V&E&G&_).
   pose proof (WbRobRetained.prefix _ _ _ _ t L (Nat.lt_le_incl _ _ (proj1 T))) as Lt.
   pose proof (proj1 (proj1 (proj2 (proj2 T)))) as I.
   destruct (PipelineAdjacentForecast.from_lane _ _ _ _ Lt i a m I U E) as (h&k&u&p&x&P&X&Y&On&D&M).
   destruct (PipelineAdjacentForecast.from_lane _ _ _ _ L O b n ltac:(lia) V G) as (r&f&v&q&y&Q&_).
   exact (across _ _ _ _ _ _ L N R A T Z h r (proj1 (proj2 (proj2 (proj2 P))))
     (proj1 (proj2 (proj2 (proj2 Q)))) k u p x f v q P X Y On D M Q).
 - split;[intros _ [W _];contradiction|intro].
   unfold expected. rewrite (proj2 (Z.eqb_neq _ _) Z).
   exact (PipelineLastFlush.backend _ _ _ _ _ _ L N R A T Z).
Qed.
Definition conflict s j:=rst (cycle s j)=true /\ active (cycle s j) O=true /\
 exists t i,ContLast.latest s j t i /\ clipped s j t i.
Lemma reduction init env s j:DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j ->
 ((rst (cycle s j)=true -> active (cycle s j) O=true ->
   forall t i, ContLast.latest s j t i -> cur (cycle s j) O=expected (cycle s t) i)
   <-> ~conflict s j).
Proof.
 intros L N. split.
 - intros H (R&A&t&i&T&X). exact (proj1 (compare _ _ _ _ _ _ L N R A T) (H R A t i T) X).
 - intros H R A t i T. apply (proj2 (compare _ _ _ _ _ _ L N R A T)).
   intro X. apply H. split;[exact R|]. split;[exact A|]. now exists t,i.
Qed.
End PipelineCrossLine.
