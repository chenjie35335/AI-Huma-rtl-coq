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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutWbRobMask HumaDutGprOrigin HumaDutGprOriginCert
 HumaDutGprOriginMatch HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprOriginCommit HumaDutSqNextReplay HumaDutSqNextDispatch
 HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutMatchPipeEdge HumaDutMatchRoutes HumaDutMatchPath
 HumaDutMatchMux HumaDutMatchReplay HumaDutWbRobRest HumaDutWbRobCapture HumaDutStq
 HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutStqFastTypeTree HumaDutStqFastTypeGate HumaDutStqFastTypeEval
 HumaDutStqFastTypePins HumaDutStqFastTypeFlow HumaDutStqFastTypeFault HumaDutStqFastTypeLink.
From Huma Require Import HumaDutPipelineDut.
Import PipelineDut.
From Huma Require Import HumaDutPipelineRob.
From Huma Require Import HumaDutStqFastTypeReplay HumaDutNpcDeepVector HumaDutNpcDeepRaw
 HumaDutStqFastTypeNormal HumaDutLdEnable HumaDutNpc.
From Huma Require Import HumaDutPipelineKind.
Module PipelineClass.
Import StqFastTypeGate StqFastTypeEval StqFastTypeFlow MatchPipe MatchDecodeBus MatchExtract GprOrigin.
Module Fault := StqFastTypeFault.
Import PipelineKind.
Definition branch c ty (ok:bool) :=
 NpcDeepVector.legal c -> ok=true -> ty=NpcDeepRaw.classify c.
Lemma raw_branch d st i : observed d st -> (i<8)%nat ->
 let p:=StqFastTypePins.port i in let q:=StqFastTypeTree.queue p in
 branch (code st q) (cut (word st (id (StqFastTypeTree.raw p))) 0 5) (accepts st q).
Proof.
 intros H I p q K O. pose proof (proj1 (NpcDeepRaw.fields _ _ _ H I K O)) as X.
 fold p q in X. rewrite X. unfold NpcDeepRaw.classify.
 destruct (code st q=?99),(code st q=?103);reflexivity.
Qed.
Theorem control init env s j i :
 DutTrace.legal init env s (S j) -> (i<8)%nat ->
 Priority.event (env j) (env (S j)) (fst(s j)) i ->
 GprOriginCommit.consistent env s j i -> LdEnable.trap (fst(s j))=false ->
 let c:=MatchReplay.dispatched s j i mod 128 in
 NpcDeepVector.legal c -> Npc.ty (fst(s j)) i=NpcDeepRaw.classify c /\ Npc.ctl (fst(s j)) i=true.
Proof.
 intros L I E U T c K.
 assert (Z0:safe branch 0 0 0) by (intros B;unfold NpcDeepVector.legal in B;cbn in B;lia).
 pose proof (selected branch raw_branch Z0 _ _ _ _ _ L I E U) as B.
 unfold safe in B. fold c in B.
 pose proof (StqFastTypeNormal.clear _ _ _ _ _ L I E T) as A.
 change (blocked (GprOrigin.source s j i)=0) in A. rewrite A in B.
 pose proof (B K eq_refl) as R. unfold Npc.ctl. rewrite (proj1 (SqNextReplay.event _ _ _ _ _ L E)),R.
 split;[reflexivity|]. unfold NpcDeepRaw.classify. destruct (c=?99),(c=?103);reflexivity.
Qed.
End PipelineClass.
