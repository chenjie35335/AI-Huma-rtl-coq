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
From Huma Require Import HumaDutPipelineAdjacentRefetch HumaDutPipelineLastPacket HumaDutPipelineLastConsume HumaDutContLast.
Module PipelineLastFlush.
Import MatchFtqRead MatchFront MatchDecodeBus.
Theorem first init env s j x i:
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j ->
 let st:=cycle s j in rst st=true -> active st O=true -> ContLast.latest s j x i ->
 word (cycle s x) 89879<>0 ->
 cur st O=NpcDeepJalRead.pc_at st (ftq st O) 0 /\
 FrontCount.clear (cycle s (S x))=true /\ PtabCount.clear (cycle s (S x))=true /\
 exists h k t p,FrontPacket.path env s j (ftq st O) h k t p /\
 (S x<k)%nat /\ IqCount.take (cycle s k)=true /\
 (forall y,(x<=y<=k)%nat -> powered (env y)=true) /\
 (forall y,(S x<=y<k)%nat -> IqCount.take (cycle s y)=false) /\
 (forall y,(S x<y<=k)%nat -> PtabCount.clear (cycle s y)=false).
Proof.
 intros L N st R A T F.
 destruct (PipelineLastPacket.first _ _ _ _ _ _ L N R A T F)
   as (Lane&Power&Clear&h&k&t&p&Path&X&Push&Run&No).
 split.
 { destruct (Stq.on_trace _ _ _ _ L) as (d&H&U).
   unfold cur. rewrite (NpcDeepPorts.retiring d st O H U ltac:(lia)).
   change (NpcDeepJalRead.pc_at st (ftq st O) (lane st O)=NpcDeepJalRead.pc_at st (ftq st O) 0).
   fold st in Lane. now rewrite Lane. }
 destruct (PipelineLastConsume.first _ _ _ _ _ _ _ _ _ _ L Power Clear Path X Push
    ltac:(intros v V;exact (proj1 (Run v V))) No) as (B&C&Z).
 split;[exact B|]. split;[exact C|]. exists h,k,t,p. exact (conj Path Z).
Qed.
Theorem backend init env s j x i:
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j ->
 let st:=cycle s j in rst st=true -> active st O=true -> ContLast.latest s j x i ->
 word (cycle s x) 89879<>0 -> cur st O=word (cycle s x) 158389.
Proof.
 intros L N st R A T F.
 destruct (first _ _ _ _ _ _ L N R A T F) as (Lane&B&C&h&k&t&p&P&K&_&Power&Idle&Run).
 pose proof (PipelineAdjacentRefetch.after _ _ _ _ L O ltac:(lia) x _ _ _ _ P K C
   ltac:(intros v V;apply Power;lia) Idle Run) as Result.
 rewrite B in Result. exact (eq_trans Lane Result).
Qed.
End PipelineLastFlush.
