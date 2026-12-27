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
Module PipelineAdjacentRefetch.
Import MatchFtqRead PipelineAdjacentBase MatchFront MatchDecodeBus PipelineAdjacentFlow.
Section Refetch.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=cycle s j.
Hypothesis L:DutTrace.legal init env s j.
Variable i:nat.
Hypothesis I:(i<8)%nat.
Lemma after x r b v q: FrontPacket.path env s j (ftq st i) r b v q ->
 (S x<b)%nat -> PtabCount.clear (cycle s (S x))=true ->
 (forall y,(x<=y<b)%nat -> powered (env y)=true) ->
 (forall y,(S x<=y<b)%nat -> IqCount.take (cycle s y)=false) ->
 (forall y,(S x<y<=b)%nat -> PtabCount.clear (cycle s y)=false) ->
 NpcDeepJalRead.pc_at st (ftq st i) 0=(if FrontCount.clear (cycle s (S x)) then word (cycle s x) 158389 else word (cycle s x) 277363).
Proof.
 intros P B C R T D.
 destruct (PipelineAdjacentLaunch.issued _ _ _ _ L i I _ _ _ _ P) as (u&Q&_&_&_&Z).
 pose proof (proj1 (proj2 P)) as J.
 pose proof (WbRobRetained.prefix _ _ _ _ (S x) L ltac:(lia)) as K.
 pose proof (PipelineFrontRefetch.next _ _ _ _ K (R x ltac:(lia)) C) as Y.
 rewrite <-Y. change (NpcDeepJalRead.pc_at st (ftq st i) 0=word (cycle s u) 168277) in Z. rewrite Z.
 pose proof (PipelineFrontFirst.first _ _ _ _ _ _ _ _ _ (S x) L P ltac:(lia) C D
   ltac:(intros y H;apply R;lia) T) as E.
 rewrite Q in E.
 destruct (FaCount.size (cycle s (S x))=?15) eqn:F.
 - injection E as ->. destruct (Frame.at_edge _ _ _ _ K) as (d&H).
   refine (PipelineFrontRefetch.held _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S(S x)) L ltac:(lia))
       (R (S x) ltac:(lia)) C _ (D (S(S x)) ltac:(lia))).
   rewrite (PipelineAdjacentLaunchGate.pulse d (cycle s (S x)) H (NpcDeepJalFaShape.bounds _ _ _ _ K) (or_introl C)),F.
   reflexivity.
 - injection E as ->. reflexivity.
Qed.
End Refetch.
Section Backend.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=cycle s j.
Hypothesis L:DutTrace.legal init env s j.
Variable i:nat.
Hypothesis I:(i<7)%nat.
Theorem backend x:StqFastTypeQNoA.rv32im s j -> rst st=true -> active st (S i)=true ->
 redirect s j i=Some x -> base st i=word (cycle s x) 158389.
Proof.
 intros N R A U.
 destruct (PipelineAdjacentConsume.first _ _ _ _ _ _ L N I R A U)
   as (F&C&h&k&t&p&P&B&_&W&T&D).
 pose proof (after _ _ _ _ L (S i) ltac:(lia) x _ _ _ _ P B C ltac:(intros;apply W;lia) T D) as E.
 now rewrite F in E.
Qed.
End Backend.
End PipelineAdjacentRefetch.
