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
Module PipelineDrobAge.
Import LoadLogic NpcDeepStaTlbPins NpcDeepStaTlbRoute.
Lemma member st q ls r:route st q ls=Some r ->
 exists l,In l ls /\ fire st q l=true /\ destination l=r.
Proof.
 induction ls as [|l ls IH];[discriminate|]. cbn [route]. destruct (fire st q l) eqn:F.
 - intros Eq. injection Eq as Eq. exists l. split;[left;reflexivity|auto].
 - intro Eq. destruct (IH Eq) as [a [I A]]. exists a;split;[now right|exact A].
Qed.
Theorem generation init env s j:
 DutTrace.legal init env s (S j) -> PipelineClosure.selected env s j -> StqFastTypeQNoA.rv32im s j ->
 let old:=fst(s j) in let i:=Slots.slot (env(S j)) in let n:=RobPhysical.index old i in
 forall t m k c,WbRobGeneration.origin env s j n t m -> PipelineDrobPf.choice env s j t k c ->
 PipelineDrobFlag.value (fst(s k)) c=bitSlice (Bus.word old (Dest.row i)) 26 27.
Proof.
 intros L E N old i n t m k c O [K [_ [_ [_ [X _]]]]].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (WbRobRetained.prefix _ _ _ _ k P ltac:(lia)) as W.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 pose proof (proj1 (PtwDrob.on_trace _ _ _ _ _ P I)) as Q.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as NA.
 pose proof (proj1 (proj2 (WbRobGeneration.held _ _ _ _ _ _ O))) as B.
 pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ P NA (FrontRetired.pending _ _ _ _ P NA))) as Dir.
 pose proof (RobHistory.event_source _ _ _ _ _ L E Dir i (Nat.le_refl i)) as Src.
 assert (Tag:PtwDrob.robno old i=Z.of_nat n).
 { unfold n,old in *. destruct j;[lia|].
   exact (eq_trans (GprOriginLink.row_id _ _ _ _ _ P I) (GprOriginCommit.occupied _ _ _ _ _ P B Src)). }
 change (PtwDrobHistory.selected (fst(s k)) (PtwDrob.robno old i)=Some (ReadZero.id (PtwDport.result c))) in X.
 fold old i in Q. rewrite (selected_at _ _ _ _ _ W Q),Tag in X.
 destruct (member _ _ _ _ X) as (l&In&F&D). unfold PipelineDrobFlag.value. rewrite <-D.
 refine (eq_trans _ (eq_sym (PipelineRobGeneration.origin _ _ _ _ i t m P I O))).
 unfold fire in F. apply andb_true_iff in F as [V R]. apply Z.eqb_eq in R.
 destruct In as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]].
 - exact (PipelineDrobStaFlag.agree _ _ _ _ _ _ _ 2%nat _ P NA O K ltac:(lia) V R).
 - exact (PipelineDrobStaFlag.agree _ _ _ _ _ _ _ 1%nat _ P NA O K ltac:(lia) V R).
 - exact (PipelineDrobStaFlag.agree _ _ _ _ _ _ _ 0%nat _ P NA O K ltac:(lia) V R).
 - exact (PipelineDrobLoadFlag.agree _ _ _ _ _ _ _ _ 17%nat P NA O K ltac:(lia) V R).
 - exact (PipelineDrobLoadFlag.agree _ _ _ _ _ _ _ _ 16%nat P NA O K ltac:(lia) V R).
 - exact (PipelineDrobLoadFlag.agree _ _ _ _ _ _ _ _ 15%nat P NA O K ltac:(lia) V R).
 - exact (PipelineDrobLoadFlag.agree _ _ _ _ _ _ _ _ 14%nat P NA O K ltac:(lia) V R).
Qed.
Theorem agree init env s j:
 DutTrace.legal init env s (S j) -> PipelineClosure.selected env s j -> StqFastTypeQNoA.rv32im s j ->
 let old:=fst(s j) in let i:=Slots.slot (env(S j)) in let n:=RobPhysical.index old i in
 CsrIrq.synchronous old=true -> PipelineTrapStepRecords.page s j ->
 forall t m k c,WbRobGeneration.origin env s j n t m -> PipelineDrobPf.choice env s j t k c ->
 PipelineDrobFlag.value (fst(s k)) c=bitSlice (Bus.word old (Dest.row i)) 26 27.
Proof. intros L E N old i n _ _. exact (generation _ _ _ _ L E N). Qed.
End PipelineDrobAge.
