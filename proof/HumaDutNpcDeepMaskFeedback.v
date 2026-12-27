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
Module NpcDeepMaskFeedback.
Import ReadZero NpcDeepMaskBase.
Record path := Path {deps:Bus.tap; a:link; b:link; c:link; f:link; u:link; v:link; w:link; z:link}.
Definition lane (l:bool):=
 if l then Path (Tap 236646 32 None 849 674) (L 53160 59 134) (L 53161 100 126)
  (L 53162 106 14) (L 53165 110 396) (L 53163 295 58) (L 53166 296 114)
  (L 56574 118 377) (L 53529 297 817)
 else Path (Tap 236617 32 None 849 645) (L 53138 59 133) (L 53139 100 125)
  (L 53140 106 13) (L 53143 110 395) (L 53141 295 57) (L 53144 296 113)
  (L 56551 118 376) (L 53518 297 811).
Lemma cert l : let p:=lane l in
 proper 32 (deps p) /\
 drives (a p) 32 (VExprBinOp VBinBAnd (tap_expr 32 (deps p)) (node 165934)) /\
 drives (b p) 1 (VExprUniOp VUniOr (op (a p))) /\
 drives (c p) 1 (la (node 236994) (op (b p))) /\
 drives (f p) 1 (VExprUniOp VUniNot (op (c p))) /\
 atwidth (u p) 1 /\ drives (v p) 1 (la (op (u p)) (op (f p))) /\
 atwidth (w p) 1 /\ drives (z p) 1 (la (op (v p)) (op (w p))).
Proof. destruct l;vm_compute;repeat split. Qed.
Definition clean st l:=RobExecute.candidate st l=true ->
 marked st (Z.to_nat (word st (RobIssue.feedback l))) (pick st 32 (deps (lane l))).
Lemma selected d st l : observed d st -> RobExecute.candidate st l=true ->
 flag st 236994=true -> Z.land (pick st 32 (deps (lane l))) (word st 165934)=0.
Proof.
 intros H X R. destruct (cert l) as (P&A&B&C&F&U&V&W&Z).
 pose proof (ArbKill.conflict _ _ H _ _ _ P A B) as D.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ C (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) D) as C0.
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ F C0) as F0.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ V (tap_bit _ _ H _ _ _ U) F0) as V0.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ Z V0 (tap_bit _ _ H _ _ _ W)) as Z0.
 assert (E:RobExecute.candidate st l=flag st (id (z (lane l)))) by (destruct l;reflexivity).
 rewrite E,(ReadRoute.bit_value _ _ _ _ Z0),R,andb_true_l,negb_involutive,!andb_true_iff,Z.eqb_eq in X. tauto.
Qed.
Definition valid (s:nat->IFF) j:=forall q,(0<q<j)%nat -> forall l,clean (fst(s q)) l.
Theorem reduce init env s j : DutTrace.legal init env s j -> valid s j ->
 NpcDeepJointRedirect.feedback s j.
Proof.
 intros L A. apply (NpcDeepJointBlock.reduce _ _ _ _ L). intros k l K [_ [C _]].
 pose proof (WbRobRetained.prefix _ _ _ _ (S k) L ltac:(lia)) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 rewrite <- (proj2 (proj2 (RobIssue.provenance _ _ _ _ _ P C))).
 exact (retain _ _ _ _ H (A (S k) ltac:(lia) l C) (selected _ _ _ H C)).
Qed.
End NpcDeepMaskFeedback.
