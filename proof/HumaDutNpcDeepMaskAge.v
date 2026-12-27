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
From Huma Require Import HumaDutNpcDeepBackLeast HumaDutNpcDeepPickOneHot HumaDutNpcDeepIqHistory HumaDutNpcDeepIqLayout HumaDutRobDoneExecute.
From Huma Require Import HumaDutNpcDeepBackGrant HumaDutNpcDeepIqStage.
From Huma Require Import HumaDutNpcDeepBackReady HumaDutNpcDeepBackFf HumaDutNpcDeepBackRead HumaDutMatchPipeEdge HumaDutRobDoneHead HumaDutNpcDeepLaunch HumaDutNpcNextOrigin.
From Huma Require Import HumaDutNpcDeepPickOrder HumaDutNpcDeepPickExclusive HumaDutNpcDeepIqActive HumaDutNpcDeepPickSelect HumaDutNpcDeepPickRequest HumaDutRobDoneSend.
From Huma Require Import HumaDutNpcDeepBackActive HumaDutNpcDeepPickAssignment.
From Huma Require Import HumaDutNpcDeepBackId HumaDutNpcDeepBackKeep HumaDutNpcDeepBackHistory HumaDutNpcDeepBackDispatch HumaDutNpcDeepIqRead HumaDutNpcDeepIqWrite HumaDutNpcDeepIqTree HumaDutGprOpIqPacket HumaDutRobDoneDispatch HumaDutRobDoneIssueData.
From Huma Require Import HumaDutNpcDeepPickOneHot HumaDutGprIqMask HumaDutMatchFtqLogic.
From Huma Require Import HumaDutNpcDeepLifeWait HumaDutRobDoneRecovery HumaDutRobDoneOccupancy HumaDutRobDoneProgress HumaDutNpcDeepJointBlock HumaDutRobDoneLaunch HumaDutRobDoneIssue HumaDutNpcDeepJointAll HumaDutNpcDeepJointLaunch HumaDutReadZero.
From Huma Require Import HumaDutNpcDeepMaskBase HumaDutNpcDeepJointRedirect.
From Huma Require Import HumaDutNpcDeepMaskPins HumaDutNpcDeepMaskHistory HumaDutNpcDeepMaskFeedback HumaDutNpcDeepLifeRow.
From Huma Require Import HumaDutNpcDeepBackTag.
Module NpcDeepMaskAge.
Import ReadZero MatchExtract NpcDeepIqLayout NpcDeepIqStage NpcDeepIqHistory NpcDeepMaskBase.
Definition tag st i:=Z.to_nat (cut (held st i) 19 7).
Definition masks st i:=cut (held st i) 38 32.
Definition aligned st :=
 forall i,(i<32)%nat -> NpcDeepBackReady.live st i=true ->
 marked st (tag st i) (masks st i).
Lemma deps d st i : observed d st -> (i<32)%nat -> active st i=false ->
 pick st 32 (NpcDeepMaskPins.deps i)=masks st i.
Proof.
 intros H I X.
 destruct (verified _ I) as (T & W & D & F & V).
 destruct (fields _ I) as [Good Width].
 pose proof (MatchTree.evaluate _ _ _ H Good) as Old. rewrite Width in Old.
 pose proof (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux d st H _ _ _ 165 _ _ _ _ _ _ D ltac:(lia)
   (tap_bit _ _ H _ _ _ T) (PhysicalPc.get d st H _ _ _ _ W) Old)) as E.
 unfold active in X. rewrite X in E.
 change (cut (word st (id (NpcDeepIqStage.source (cell i)))) 38 32=masks st i).
 rewrite E. reflexivity.
Qed.
Theorem queue init env s k :
 DutTrace.legal init env s k ->
 (forall q,(0<q<k)%nat -> aligned (fst(s q))) ->
 NpcDeepJointLaunch.repair s k.
Proof.
 intros L R l A n t m _ _ (i&B&_&Y) q Q _.
 pose proof (proj1 (proj2 B)) as I.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (NpcDeepBackRead.current _ _ l _ H I Y) as X.
 pose proof (NpcDeepLifeRow.duration _ _ _ _ _ _ L B X) as Run.
 destruct (NpcDeepMaskHistory.history _ _ _ _ _ _ L B X q Q) as [Live P].
 pose proof (WbRobRetained.prefix _ _ _ _ q L ltac:(lia)) as Lq.
 destruct (Frame.at_edge _ _ _ _ Lq) as [e G].
 assert (T:tag (fst(s q)) i=n).
 { unfold n,tag,RobIssueData.source.
   rewrite (showChannel l),(NpcDeepIqRead.read _ _ _ _ H (idxBound l)
      (NpcDeepPickOneHot.selected _ _ _ _ H (idxBound l) I Y)).
   assert (U:bound s t q i).
   { split;[lia|]. split;[exact I|]. intros;apply (proj2 (proj2 B));lia. }
   rewrite (NpcDeepBackTag.stable _ _ _ _ _ _ Lq U ltac:(intros r J;exact (proj1 (Run r ltac:(lia))))).
   exact (f_equal Z.to_nat (eq_sym (NpcDeepBackTag.stable _ _ _ _ _ _ L B
       ltac:(intros r J;exact (proj1 (Run r J)))))). }
 rewrite <- T. apply (retain _ _ _ _ G (R q ltac:(lia) i I Live)).
 rewrite <- (deps _ _ _ G I (proj2 (proj2 B) _ Q)).
 exact (NpcDeepMaskPins.detected _ _ _ G I P (proj2 (Run q ltac:(lia)))).
Qed.
End NpcDeepMaskAge.
