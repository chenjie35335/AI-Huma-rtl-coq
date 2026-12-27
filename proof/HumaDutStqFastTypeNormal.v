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
From Huma Require Import HumaDutStqFastTypeRetire HumaDutStqFastTypePf HumaDutStqFastTypeStore
 HumaDutStqFastTypeReplay HumaDutLdEnable.
From Huma Require Import HumaDutPipelineKind.
Module StqFastTypeNormal.
Theorem clear start env s j i :
 DutTrace.legal start env s (S j) -> (i<8)%nat ->
 Priority.event (env j) (env (S j)) (fst (s j)) i ->
 LdEnable.trap (fst (s j))=false ->
 StqFastTypeReplay.blocked (GprOrigin.source s j i)=0.
Proof.
 intros L I E T. destruct j as [|j];[reflexivity|].
 exact (StqFastTypePf.clean _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I
   (StqFastTypeRetire.clean _ _ _ _ _ L I E T)).
Qed.
Theorem exact_codes start env s j i :
 DutTrace.legal start env s (S j) -> (i<8)%nat ->
 Priority.event (env j) (env (S j)) (fst (s j)) i ->
 LdEnable.trap (fst (s j))=false ->
 GprOriginCommit.consistent env s j i ->
 let x:=MatchReplay.dispatched s j i in let ty:=fst (SqNextReplay.selected s j i) in
 (ty=6 <-> x mod 128=35) /\ (ty=5 <-> x mod 128=3).
Proof.
 intros L I E T K x ty.
 pose proof (StqFastTypeReplay.selected _ _ _ _ _ L I E K) as [A B].
 pose proof (clear _ _ _ _ _ L I E T) as Z0.
 change (PipelineKind.blocked (GprOrigin.source s j i)=0) in Z0.
 rewrite Z0 in A,B.
 fold x ty in A,B. rewrite <- !Z.eqb_eq,A,B,Z.eqb_refl,!andb_true_r. split;reflexivity.
Qed.
Theorem ordinary start env s j i :
 DutTrace.legal start env s (S j) -> (i<8)%nat ->
 Priority.event (env j) (env (S j)) (fst (s j)) i ->
 LdEnable.trap (fst (s j))=false ->
 RobHistory.redirects env s j ->
 let x:=MatchReplay.dispatched s j i in let ty:=fst (SqNextReplay.selected s j i) in
 (StqProtocol.stores (LoadHistory.key x)=true -> ty=6) /\
 (LoadHistory.loads (LoadHistory.key x)=true -> ty=5).
Proof.
 intros L I E T R x ty.
 destruct (exact_codes _ _ _ _ _ L I E T (or_intror (RobHistory.valid_redirect _ _ _ _ R))) as [A B].
 split;intro S;[apply A;exact (StqFastTypeStore.store_opcode _ S)|apply B;exact (StqFastTypeStore.load_opcode _ S)].
Qed.
End StqFastTypeNormal.
