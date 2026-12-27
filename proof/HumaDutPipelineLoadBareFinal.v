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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutExLoadMaskCore HumaDutExLoadTree HumaDutExLoadSteps HumaDutExLoadOrder
  HumaDutExLoadAudit HumaDutExLoadTimeline HumaDutExLoadLatest HumaDutExLoadLast
  HumaDutExLoadMux HumaDutExLoadPaths HumaDutExLoadResponse HumaDutExLoadPackets
  HumaDutExLoadFinal HumaDutExLoadQueue HumaDutExLoadObserver HumaDutExLoadWidth
  HumaDutExLoadArray HumaDutExLoadValue HumaStore.
From Huma Require Import HumaDutExLoadOrigin HumaDutExLoadResolve HumaDutPipelineLoadPfCheck HumaDutPipelineLoadPfFold HumaDutPipelineLoadPfFlags HumaDutWbRobLanes HumaDutWbRobLoadFire HumaDutWbRobLoadRows HumaDutWbRobRest HumaDutWbRobEdge HumaDutWbRobMask HumaDutWbRobTail0 HumaDutWbRobTail1 HumaDutWbRobTail2 HumaDutWbRobTail3 HumaDutWbRobTail4 HumaDutWbRobTail5 HumaDutWbRobTail6 HumaDutWbRobTail7.
From Huma Require Import HumaDutPipelineLoadPfPort HumaDutRobFlags HumaDutExLoadAgIssue HumaDutNpcDeepLdIqLsuFault HumaDutLdOwnerRead.
From Huma Require Import HumaDutNpcBankCheck HumaDutNpcDeepLdIqLsuPort HumaDutNpcDeepLdAg.
From Huma Require Import HumaDutPipelineLoadBareAge HumaDutPipelineLoadBarePort HumaDutPipelineLoadBareSafe
 HumaDutStqFastTypeQNoA HumaDutWbRobGeneration HumaDutStqStaMode HumaDutWbRobRetained.
Module PipelineLoadBareFinal.
Theorem clean init env s j n t m k b:
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j ->
 WbRobGeneration.origin env s j n t m -> (S t<k<j)%nat ->
 StqStaMode.direct (fst(s j))=true -> (6<=b<10)%nat ->
 word (fst(s k)) (id (WbRobLanes.address (PipelineLoadPfPort.lane b)))=Z.of_nat n ->
 PipelineLoadPfFlags.fault (fst(s k)) b=false.
Proof.
 intros L N O T D I A. destruct (PipelineLoadPfFlags.fault _ _) eqn:F;[|reflexivity].
 destruct (PipelineLoadBarePort.witness _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) I A F)
   as (q&Q&U&E&P).
 pose proof (PipelineLoadBareAge.alloc _ _ _ _ _ _ _ _ _ L (StqFastTypeQNoA.plain _ _ _ _ L N) O T Q U E) as B.
 rewrite (PipelineLoadBareSafe.safe _ _ _ _ _ _ _ k _ L O ltac:(lia) D Q B) in P. discriminate P.
Qed.
End PipelineLoadBareFinal.
