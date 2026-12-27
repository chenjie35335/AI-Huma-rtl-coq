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
From Huma Require Import HumaDutPipelineDrobPf HumaDutPipelineDrobLoadFlag HumaDutPipelineDrobStaFlag
 HumaDutPipelineDrobFlag HumaDutPipelineRobGeneration HumaDutNpcDeepStaTlbPins HumaDutNpcDeepStaTlbRoute
 HumaDutNpcDeepStaTlbLdArray HumaDutNpcDeepStaTlbOwner HumaDutPipelineClosure.
From Huma Require Import HumaDutPipelineDrobAge HumaDutPipelineDrobEdge HumaDutPipelinePermissionRead
 HumaDutPipelinePermissionRetire HumaDutPipelineDataPermAll HumaDutPipelineDataBypassConsumed
 HumaDutPipelineDataIndices HumaDutNpcDeepStaTlbLast HumaDutNpcDeepStaTlbStable
 HumaDutNpcDeepStaTlbMode HumaDutPipelineDataGap HumaDutPtwNextAccess HumaDutStqWrite HumaDutReclaim
 HumaDutPipelineStoreWalkLast HumaDutPipelineDataPermLoad.
From Huma Require Import HumaDutPipelineDrobTag HumaDutNpcDeepStaTlbLdGate HumaDutNpcDeepStaTlbCompete.
From Huma Require Import HumaDutPipelineSv32Load HumaDutPipelineSv32Store HumaDutPipelineDataPerm.
Module PipelineFaultPort.
Import NpcDeepStaTlbPins NpcDeepStaTlbRoute.
Definition source st n u :=
 (exists l,(14<=l<18)%nat /\ u=(l-14)%nat /\ NpcDeepStaTlbLdGate.sent st l /\
   Bus.pick st 7 (rob (NpcDeepStaTlbLdArray.lane l))=Z.of_nat n) \/
 (exists l,(l<3)%nat /\ u=(4+l)%nat /\ NpcDeepStaTlbCompete.request st l /\
   Bus.pick st 7 (rob (NpcDeepStaTlbOwner.lane_at l))=Z.of_nat n).
Lemma decode st n p:route st (Z.of_nat n) lanes=Some p ->
 exists u,(u<7)%nat /\ p=PipelineDataIndices.port u /\ source st n u.
Proof.
 intro A. destruct (PipelineDrobAge.member _ _ _ _ A) as (l&M&F&<-).
 unfold fire in F. apply andb_true_iff in F as [V R]. apply Z.eqb_eq in R.
 destruct M as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]].

 - exists 6%nat. split;[lia|]. split;[reflexivity|]. right. exists 2%nat. split;[lia|]. split;[reflexivity|exact (conj V R)].
 - exists 5%nat. split;[lia|]. split;[reflexivity|]. right. exists 1%nat. split;[lia|]. split;[reflexivity|exact (conj V R)].
 - exists 4%nat. split;[lia|]. split;[reflexivity|]. right. exists 0%nat. split;[lia|]. split;[reflexivity|exact (conj V R)].
 - exists 3%nat. split;[lia|]. split;[reflexivity|]. left. exists 17%nat. split;[lia|]. split;[reflexivity|exact (conj V R)].
 - exists 2%nat. split;[lia|]. split;[reflexivity|]. left. exists 16%nat. split;[lia|]. split;[reflexivity|exact (conj V R)].
 - exists 1%nat. split;[lia|]. split;[reflexivity|]. left. exists 15%nat. split;[lia|]. split;[reflexivity|exact (conj V R)].
 - exists 0%nat. split;[lia|]. split;[reflexivity|]. left. exists 14%nat. split;[lia|]. split;[reflexivity|exact (conj V R)].
Qed.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let n:=RobPhysical.index old i.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis Y:CsrIrq.synchronous old=true.
Hypothesis Pg:PipelineTrapStepRecords.page s j.
Theorem origin:exists t m k u,WbRobGeneration.origin env s j n t m /\
 (S t<k<j)%nat /\ (u<7)%nat /\ source (fst(s k)) n u /\ PipelineDrobLast.silent s k j n /\
 PtwDrobHistory.origin s j i k (PipelineDataIndices.port u).
Proof.
 destruct (PipelineDrobPf.written _ _ _ _ L E N Y Pg) as (t&m&k&c&O&[K [_ Last]]).
 pose proof (proj1 (proj2 (proj2 Last))) as X.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as NA.
 pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ P NA (FrontRetired.pending _ _ _ _ P NA))) as Dir.
 pose proof (RobHistory.event_source _ _ _ _ _ L E Dir i (Nat.le_refl i)) as Src.
 destruct (WbRobGeneration.held _ _ _ _ _ _ O) as (Time&B&_).
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 assert (Tag:PtwDrob.robno old i=Z.of_nat n).
 { unfold n,old in *. destruct j;[lia|].
   exact (eq_trans (GprOriginLink.row_id _ _ _ _ _ P I) (GprOriginCommit.occupied _ _ _ _ _ P B Src)). }
 pose proof (WbRobRetained.prefix _ _ _ _ k P ltac:(lia)) as W.
 pose proof (proj1 (PtwDrob.on_trace _ _ _ _ _ P I)) as Q.
 change (PtwDrobHistory.selected (fst(s k)) (PtwDrob.robno old i)=Some (ReadZero.id (PtwDport.result c))) in X.
 fold old i in Q. rewrite (selected_at _ _ _ _ _ W Q),Tag in X.
 destruct (decode _ _ _ X) as (u&U&D&V).
 exists t,m,k,u. split;[exact O|]. split;[exact K|]. split;[exact U|]. split;[exact V|].
 split.
 { intros p R. apply PipelineDrobLast.avoids.
   rewrite <- (selected_at _ _ _ _ (Z.of_nat n) (WbRobRetained.prefix _ _ _ _ p P ltac:(lia)) ltac:(lia)).
   rewrite <-Tag. exact (proj2 (proj2 (proj2 (proj2 Last)) p R)). }
 rewrite <-D. exact (conj (PipelineDrobTag.same _ _ _ _ L E N Y Pg) Last).
Qed.
Theorem denied t m k u:
 WbRobGeneration.origin env s j n t m -> (S t<k<j)%nat ->
 PtwDrobHistory.origin s j i k (PipelineDataIndices.port u) ->
 StqStaMode.direct old=false -> Nat.leb 4 u=(Bus.word old 89888=?16) ->
 ~PipelineDataPerm.packet (fst(s k)) u ->
 (if Bus.word old 89888=?16 then PipelineSv32Store.permit old i=false else PipelineSv32Load.permit old i=false).
Proof.
 intros O K Z D W No.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (PipelinePermissionRetire.retire init env s j (S t) n k u _ P (proj1 O) ltac:(lia)
   (proj1 (Slots.on_trace _ _ _ _ L)) Z W) as A.
 unfold PipelineSv32Store.permit,PipelineSv32Load.permit. rewrite D.
 destruct (Bus.word old 89888=?16);
 rewrite PipelineDataGap.pair; apply andb_false_iff;right;apply not_true_is_false;
 intro H;apply No;exact (proj2 A H).
Qed.
End Trace.
End PipelineFaultPort.
