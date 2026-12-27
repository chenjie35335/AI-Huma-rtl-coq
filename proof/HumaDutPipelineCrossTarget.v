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
Module PipelineCrossTarget.
Import MatchFtqRead MatchFront PipelineAdjacentFlow.
Section Target.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j i:nat).
Let st:=cycle s j.
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis I:(i<8)%nat.
Hypothesis R:rst st=true.
Hypothesis A:active st i=true.
Hypothesis Z0:word st 89879=0.
Lemma plain:Npc.ctl st i=false -> PipelineAdjacentPlain.plain (Sequential.fetch env s j i).
Proof.
 intro C. unfold PipelineAdjacentPlain.plain. cbv zeta.
 set (op:=Sequential.fetch env s j i mod 128).
 pose proof (proj1 (Z.eqb_eq _ _) A) as V.
 pose proof I as B.
 destruct (PipelineExtend.extend _ _ _ _ _ L N B R V) as (e&u&K&M&E&Z&D).
 pose proof (DutEdge.previous _ _ _ _ K) as P.
 pose proof (proj1 (D j (le_n j))) as G.
 assert (T:LdEnable.trap (fst(u j))=false).
 { rewrite G. destruct (Frame.at_edge _ _ _ _ L) as [d H].
   apply (CsrPathTrapHeld.quiet d st H). unfold flag. now rewrite Z0. }
 pose proof (FrontRetired.history _ _ _ _ P M) as Hist.
 pose proof (FrontRetired.active _ _ _ _ K) as U. cbv zeta in U. rewrite Z in U.
 pose proof (proj1 (FrontRetired.exact_word _ _ _ _ _ P (U E Hist))) as X.
 rewrite <-(Sequential.instruction _ _ _ _ _ P B),G,(Sequential.instruction _ _ _ _ _ L B) in X.
 pose proof (PipelineClass.control _ _ _ _ _ K B E (SharedIssue.consistent _ _ _ _ i P (or_intror Hist)) T) as W.
 cbv zeta in W. rewrite X,G in W. change (fst (s j)) with st in W. fold op in W.
 assert (H:~NpcDeepVector.legal op) by (intro H;rewrite (proj2 (W H)) in C;discriminate).
 unfold NpcDeepVector.legal in H. tauto.
Qed.
Theorem expected: FrontSweep.known s j (ftq st i) -> redirect s j i=None ->
 (if Npc.ctl st i then Npc.target st i else (cur st i+4) mod 2^32)=
 (if dir st i then NpcDeepJalRead.target st (ftq st i) else (cur st i+4) mod 2^32).
Proof.
 intros K D. destruct (Npc.ctl st i) eqn:C.
 - exact (PipelineCrossControl.correct _ _ _ _ _ L N I R A Z0 C D).
 - unfold dir,st. now rewrite (PipelineAdjacentPlain.from_packet _ _ _ _ i L I K (plain C)).
Qed.
End Target.
End PipelineCrossTarget.
