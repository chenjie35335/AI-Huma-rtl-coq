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
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutGprCommit HumaDutWb.
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutGprPermit
 HumaDutMatchRoutes HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.
From Huma Require Import HumaDutGprPositiveMask.
From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprPositiveFields.
From Huma Require Import HumaDutGprPositiveFlow HumaDutStqFastTypeFault.
From Huma Require Import HumaDutGprPositiveReplay HumaDutGprAddr HumaDutRdPlan HumaDutRdLookup
 HumaDutRdDecode HumaDutNoWrite HumaDutUpper HumaDutResultRd HumaDutLoadDecode HumaDutUValue.
From Huma Require Import HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutFetchLine
 HumaDutExLoadReplay HumaDutChecker HumaDutCapture0.
From Huma Require Import HumaDutGprPositiveAddress HumaDutStqFastTypePf HumaDutCsrEvent HumaDutGprSplit
 HumaDutGprData HumaDutGprTrace HumaDutRobMask.
From Huma Require Import HumaDutGprPositive HumaDutStqFastTypeRetire HumaDutLdEnable
 HumaDutLdStep HumaDutRdStep HumaDutExDivRoute HumaDutWbRobExplain HumaDutWbRobExecution
 HumaDutWbRobTransition HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobNonzero
 HumaDutWbRobExclusive HumaDutWbRobPacket HumaDutWbRobCommit HumaDutWbRob
 HumaDutArbIssue HumaDutArbExec HumaDutArbInteger HumaDutArbProducer HumaDutArbKill.
From Huma Require Import HumaDutStq HumaDutStqUpdate HumaDutStqWrite HumaDutRobDoneTally
 HumaDutNpcDeepPickCount HumaDutNpcDeepPickCompare HumaDutNpcDeepPickSelect HumaDutNpcDeepIqRoute HumaDutRobDoneOffers.
From Huma Require Import HumaDutNpcDeepBackLeast HumaDutNpcDeepLdIqOneHot HumaDutNpcDeepLdIqLayout HumaDutRobDoneExecute.
From Huma Require Import HumaDutNpcDeepLdIqStage.
From Huma Require Import HumaDutNpcDeepLdIqReady HumaDutMatchPipeEdge HumaDutRobDoneHead HumaDutNpcDeepLaunch HumaDutNpcNextOrigin.
From Huma Require Import HumaDutNpcDeepLdIqOrder HumaDutNpcDeepLdIqExclusive HumaDutNpcDeepLdIqActive HumaDutNpcDeepPickSelect HumaDutNpcDeepPickRequest HumaDutRobDoneSend.
Module NpcDeepLdIqAllocated.
Import ReadZero MatchExtract MatchTree.
Lemma reduced d st l b n : observed d st -> well b -> width_of_tree b=Z.of_nat n ->
 drives l 1 (VExprUniOp VUniOr (expr b)) -> flag st (id l)=true ->
 exists i,(i<n)%nat /\ cut (contents st b) (Z.of_nat i) 1=1.
Proof.
 intros H W B T A. destruct (evaluate d st _ H W) as [R E].
 assert (Q:contents st b<>0).
 { intro D.
   assert (F:PhysicalGuard.read d st (id l) false).
   { apply (compute _ _ H _ _ _ _ _ _ T).
     unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in E. rewrite E.
     change (value 1 (Z.land ((Z.b2z (negb ((contents st b mod 2^width_of_tree b)=?0)) mod 2) mod 2) 1)=value 1 0).
     rewrite (Z.mod_small _ _ R),D. reflexivity. }
   rewrite (ReadRoute.bit_value _ _ _ _ F) in A. discriminate A. }
 rewrite B in R. destruct (NpcDeepBackLeast.first (contents st b) n ltac:(rewrite (Z.mod_small _ _ R);exact Q))
   as (i&I&X&_). exists i. split;[exact I|]. rewrite <-Reclaim.extract in X by lia. exact (proj1 (Z.eqb_eq _ _) X).
Qed.
Lemma allocation d st i : observed d st -> (i<64)%nat ->
 NpcDeepLdIqStage.active st i=true ->
 exists p,(p<6)%nat /\ pick st 1 (NpcDeepLdIqLayout.put i p)=1 /\
 flag st (id (NpcDeepLdIqExclusive.valid p))=true.
Proof.
 intros H I E. pose proof (proj2 (in_seq 64 0 i) ltac:(lia)) as K.
 pose proof (checked _ _ (proj1 (forallb_forall _ _) NpcDeepLdIqActive.valid _ K)) as V.
 pose proof (GprPositivePins.unary_ok _ _ _ _ (proj1 (forallb_forall _ _) NpcDeepLdIqActive.pins _ K)) as T.
 destruct (reduced d st _ _ 6 H V eq_refl T E) as (p&P&X).
 rewrite (extract st _ (Z.of_nat p) 1 _ _ V ltac:(lia) ltac:(lia) ltac:(change (Z.of_nat p+1<=6);lia)
   (NpcDeepLdIqActive.member i p P)) in X.
 exists p. split;[exact P|]. split;[exact X|].
 pose proof (MatchFtqBus.same _ _ _ _ _ (NpcDeepLdIqOrder.sent _ _ H p P)) as D.
 change (bitSlice (word st (id (NpcDeepLdIqExclusive.pin p))) (Z.of_nat i) (Z.of_nat i+1)=1) in X.
 apply Z.eqb_eq in X. rewrite Reclaim.extract,D,Z.land_spec in X by lia.
 unfold NpcDeepLdIqOrder.bits in X. destruct (flag st (id (NpcDeepLdIqExclusive.valid p)));[reflexivity|].
 rewrite Z.bits_0,andb_false_r in X. discriminate X.
Qed.
End NpcDeepLdIqAllocated.
