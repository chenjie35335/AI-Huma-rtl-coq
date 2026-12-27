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
Module PipelineAdjacentLaunch.
Import MatchFtqRead PipelineAdjacentBase MatchFront.
Section Launch.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst(s j).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Variable i:nat.
Hypothesis I:(i<7)%nat.
Hypothesis R:rst st=true.
Hypothesis A:active st (S i)=true.
Lemma second:exists r b v q,FrontPacket.path env s j (ftq st (S i)) r b v q.
Proof.
 destruct (PipelineAdjacentOrigin.pair _ _ _ _ L N i I R A) as [_ [U (a&m&b&n&_&B&_)]].
 destruct (PipelineAdjacentRank.get _ _ _ _ _ _ _ L U B) as (h&H&X&W&_).
 rewrite X in W. exact (FrontPacket.origin _ _ _ _ _ L (ex_intro _ h (conj H W))).
Qed.
End Launch.
Section Fetch.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst(s j).
Hypothesis L:DutTrace.legal init env s j.
Variable i:nat.
Hypothesis I:(i<8)%nat.
Theorem issued r b v q:FrontPacket.path env s j (ftq st i) r b v q ->
 exists u,q=S(S u) /\ FaCount.push (cycle s u)=true /\
 FetchOrder.fetched s j b u /\ FetchOrder.predicted s j b u /\
 NpcDeepJalRead.pc_at st (ftq st i) 0=word (cycle s u) 168277.
Proof.
 intro P.
 destruct (FetchOrder.origins _ _ _ _ _ _ _ _ _ L P) as (t&u&F&G&Q&_&V&_&E).
 pose proof (RankAligned.same _ _ _ _ _ _ _ L F G) as J. subst t.
 exists u. refine (conj Q (conj V (conj F (conj G _)))).
 destruct P as (_&H&_&W&D&_).
 destruct (Stq.on_trace _ _ _ _ L) as (d&M&U).
 destruct (MatchFtqRead.read d st i M U ltac:(lia)) as (K&_).
 pose proof (proj2 (proj2 (NpcDeepJalWriteHistory.latest _ _ _ _ _ 0 _ L K ltac:(lia) W))) as T.
 fold (cycle s r) in T.
 rewrite (NpcDeepJalFifoLane.origin _ _ _ _ _ 0 (WbRobRetained.prefix _ _ _ _ r L ltac:(lia)) ltac:(lia) D) in T.
 change (NpcDeepJalRead.pc_at st (ftq st i) 0=NpcDeepJalFifoLane.pc (cycle s b) 0 mod 2^32) in T.
 unfold NpcDeepJalFifoLane.pc in T. rewrite Z.mul_0_r,Z.add_0_r,E,Z.mod_mod in T by lia.
 destruct (NpcDeepJalFaLive.span _ _ _ _ _ _ L F) as (Y&_).
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ u L ltac:(lia))) as [e B].
 rewrite T. apply Z.mod_small.
 exact (proj1 (PhysicalPc.get e (cycle s u) B 168277 32 57 328 ltac:(vm_compute;auto))).
Qed.
End Fetch.
End PipelineAdjacentLaunch.
