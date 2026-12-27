From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineLoadReport HumaDutStqFastTypeStore HumaDutIrqWinner.

From Huma Require Import HumaDutPipelineLoadPayload.
From Huma Require Import HumaDutStqDataVersion HumaDutAddMove.
From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadAgIssue HumaDutExLoadLast
 HumaDutExLoadRetire HumaDutPipelineLoadEffective HumaDutPipelineLoadPaHistory HumaDutWbRobRetained.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdOwnerRead.

From Huma Require Import HumaDutPipelineLoadPaRoute HumaDutPipelineLoadAgOwner
 HumaDutPipelineLoadAgSent HumaDutPipelineLoadAgLatch HumaDutPipelineLoadAgStay HumaDutCsrPathFlow
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutGprOriginLink HumaDutGprLastOp
 HumaDutStqFastTypeRetire HumaDutWbRobNonzero HumaDutGprPositive HumaDutWbRobOrdinary
 HumaDutOrdinaryEntry HumaDutStqWrite.
From Huma Require Import HumaDutLoadCore HumaDutGuard HumaDutPipelineLoadPfEdge HumaDutPipelineLoadPfFold HumaDutRobFlags HumaDutSqNextFields HumaDutRobDoneCursor HumaDutRobDonePort HumaDutSqNextEntries HumaDutWbRobRest HumaDutDest HumaDutExLoadTimeline HumaDutWbRobEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutNpcDeepLifeWait HumaDutFrontRetired HumaDutNpcDeepTagUnited HumaDutWbRobGeneration HumaDutWbRobLoadExpect HumaDutCsrPathCompletion HumaDutStqFastTypeReplay HumaDutStqFastTypeNormal HumaDutStqFastTypeEval HumaDutStqFastTypeLink HumaDutLdOwnerOrigin HumaDutWbRobEnqueue HumaDutMatchDispatch HumaDutCapture HumaDutRobDoneHistory HumaDutWbRobTransition.
From Huma Require Import HumaDutLdEnable.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineLoadReport HumaDutStqFastTypeStore HumaDutIrqWinner.

From Huma Require Import HumaDutPipelineLoadPayload.
From Huma Require Import HumaDutStqDataVersion HumaDutAddMove.
From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadAgIssue HumaDutExLoadLast
 HumaDutExLoadRetire HumaDutPipelineLoadEffective HumaDutPipelineLoadPaHistory HumaDutWbRobRetained.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdOwnerRead.

From Huma Require Import HumaDutPipelineLoadPaRoute HumaDutPipelineLoadAgOwner
 HumaDutPipelineLoadAgSent HumaDutPipelineLoadAgLatch HumaDutPipelineLoadAgStay HumaDutCsrPathFlow
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutGprOriginLink HumaDutGprLastOp
 HumaDutStqFastTypeRetire HumaDutWbRobNonzero HumaDutGprPositive HumaDutWbRobOrdinary
 HumaDutOrdinaryEntry HumaDutStqWrite.
From Huma Require Import HumaDutLoadCore HumaDutGuard HumaDutPipelineLoadPfEdge HumaDutPipelineLoadPfFold HumaDutRobFlags HumaDutSqNextFields HumaDutRobDoneCursor HumaDutRobDonePort HumaDutSqNextEntries HumaDutWbRobRest HumaDutDest HumaDutExLoadTimeline HumaDutWbRobEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutNpcDeepLifeWait HumaDutFrontRetired HumaDutNpcDeepTagUnited HumaDutWbRobGeneration HumaDutWbRobLoadExpect HumaDutCsrPathCompletion HumaDutStqFastTypeReplay HumaDutStqFastTypeNormal HumaDutStqFastTypeEval HumaDutStqFastTypeLink HumaDutLdOwnerOrigin HumaDutWbRobEnqueue HumaDutMatchDispatch HumaDutCapture HumaDutRobDoneHistory HumaDutWbRobTransition.
From Huma Require Import HumaDutPipelineLoadPfDemand HumaDutPipelineLoadPfExclusive HumaDutPipelineLoadPfClear HumaDutPipelineLoadPfClaim HumaDutNpcDeepLdIqSc HumaDutNpcDeepPartSource HumaDutWbRobCommit.
From Huma Require Import HumaDutLdEnable.

From Huma Require Import HumaDutPipelineTrapStepPulse HumaDutPipelineTrapStepFault HumaDutPipelineTrapBackReduced
 HumaDutStqFastTypePf HumaDutRobFlags HumaDutDest HumaDutCsrPathCommit HumaDutStqProtocol HumaDutCsrIrq.
From Huma Require Import HumaDutPipelineSyncFetch HumaDutPipelineSyncPfRob HumaDutPipelineLoadBareFinal
 HumaDutPipelineStqDirect HumaDutPipelineTrapStepRecords HumaDutStqStaMode HumaDutPipelineWalk
 HumaDutPtwNextLineRecords HumaDutPipelineDirect.
From Huma Require Import HumaDutPipelineDrobLast HumaDutPipelineDrobStaAge HumaDutPipelineDrobLdAge HumaDutPipelineLoadBarePort
 HumaDutPipelineLoadPfFlags HumaDutPtwNextDrob HumaDutPtwNextDport HumaDutPtwNextDrobHistory HumaDutPtwNextDrobRead
 HumaDutGprOriginCommit HumaDutGprOriginLink HumaDutWbRobRetained HumaDutReadZero HumaDutWalkNext.
From Huma Require Import HumaDutPipelineDrobPulse HumaDutPipelineDrobPf HumaDutPipelineDrobLoadPkt HumaDutPipelineDrobStaPkt
 HumaDutNpcDeepStaTlbRoute HumaDutNpcDeepStaTlbPins HumaDutNpcDeepStaTlbStable HumaDutNpcDeepLoadTlbChannel HumaDutNpcDeepStaTlbChannel.
Module PipelineDrobPort.
Import LoadLogic NpcDeepStaTlbPins NpcDeepStaTlbRoute.
Lemma member st q ls r:route st q ls=Some r ->
 exists l,In l ls /\ flag st (ReadZero.id(valid l))=true /\ destination l=r.
Proof.
 induction ls as [|l ls IH];[discriminate|]. cbn [route]. destruct (fire st q l) eqn:F.
 - intros Eq. injection Eq as Eq. exists l. split;[left;reflexivity|split;[exact (proj1 (andb_prop _ _ F))|exact Eq]].
 - intro Eq. destruct (IH Eq) as [a [I A]]. exists a;split;[now right|exact A].
Qed.
Lemma routed init env s k l:DutTrace.legal init env s k -> (0<k)%nat ->
 StqStaMode.direct (fst(s k))=false -> In l lanes -> flag (fst(s k)) (ReadZero.id(valid l))=true ->
 word (fst(s k)) (destination l)<>0.
Proof.
 intros L K M [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]] V.
 - exact (PipelineDrobStaPkt.packet _ _ _ _ 2%nat L K ltac:(lia) M V).
 - exact (PipelineDrobStaPkt.packet _ _ _ _ 1%nat L K ltac:(lia) M V).
 - exact (PipelineDrobStaPkt.packet _ _ _ _ 0%nat L K ltac:(lia) M V).
 - exact (PipelineDrobLoadPkt.packet _ _ _ _ 3%nat L K ltac:(lia) M V).
 - exact (PipelineDrobLoadPkt.packet _ _ _ _ 2%nat L K ltac:(lia) M V).
 - exact (PipelineDrobLoadPkt.packet _ _ _ _ 1%nat L K ltac:(lia) M V).
 - exact (PipelineDrobLoadPkt.packet _ _ _ _ 0%nat L K ltac:(lia) M V).
Qed.
Theorem packet init env s j t m k c:
 DutTrace.legal init env s (S j) -> StqFastTypeQNoA.rv32im s j ->
 let old:=fst(s j) in let i:=Slots.slot (env(S j)) in let n:=RobPhysical.index old i in
 StqStaMode.direct old=false -> WbRobGeneration.origin env s j n t m ->
 PipelineDrobPf.choice env s j t k c -> word (fst(s k)) (ReadZero.id (PtwDport.result c))<>0.
Proof.
 intros L _ old i n M O [K [_ [_ [_ [X _]]]]].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (WbRobRetained.prefix _ _ _ _ k P ltac:(lia)) as W.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 pose proof (proj1 (PtwDrob.on_trace _ _ _ _ _ P I)) as Q.
 change (PtwDrobHistory.selected (fst(s k)) (PtwDrob.robno (fst(s j)) (Slots.slot (env(S j))))=Some (ReadZero.id (PtwDport.result c))) in X.
 rewrite (selected_at _ _ _ _ _ W Q) in X.
 destruct (member _ _ _ _ X) as (l&B&F&D). rewrite <-D.
 refine (routed _ _ _ _ _ W ltac:(lia) _ B F).
 rewrite (NpcDeepStaTlbStable.stable _ _ _ _ _ k _ P (proj1 O) ltac:(lia)). exact M.
Qed.
End PipelineDrobPort.
