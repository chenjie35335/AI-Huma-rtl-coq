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
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutMatchRoutes
 HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.





From Huma Require Import HumaDutStqFastTypeFault.
From Huma Require Import HumaDutGprAddr HumaDutRdPlan HumaDutRdLookup HumaDutRdDecode HumaDutNoWrite
 HumaDutUpper HumaDutResultRd HumaDutLoadDecode HumaDutUValue.
From Huma Require Import HumaDutGprOriginCommit HumaDutFetchLine HumaDutExLoadReplay HumaDutChecker
 HumaDutCapture0.
From Huma Require Import HumaDutStqFastTypePf HumaDutCsrEvent HumaDutGprSplit HumaDutGprData
 HumaDutGprTrace HumaDutRobMask.
From Huma Require Import HumaDutStqFastTypeRetire HumaDutLdEnable HumaDutLdStep HumaDutRdStep
 HumaDutExDivRoute HumaDutWbRobExplain HumaDutWbRobExecution HumaDutWbRobTransition
 HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobNonzero HumaDutWbRobExclusive HumaDutWbRobPacket
 HumaDutWbRobCommit HumaDutWbRob HumaDutArbIssue HumaDutArbExec HumaDutArbInteger HumaDutArbProducer
 HumaDutArbKill.
From Huma Require Import HumaDutStq HumaDutStqUpdate HumaDutStqWrite HumaDutRobDoneTally
 HumaDutRobDoneOffers.
From Huma Require Import HumaDutRobDoneExecute.

From Huma Require Import HumaDutMatchPipeEdge HumaDutRobDoneHead HumaDutNpcDeepLaunch
 HumaDutNpcNextOrigin.
From Huma Require Import HumaDutRobDoneSend.

From Huma Require Import HumaDutRobDoneDispatch HumaDutRobDoneIssueData.
From Huma Require Import HumaDutMatchFtqLogic.
From Huma Require Import HumaDutExLoadBits.
From Huma Require Import HumaDutWbRobEnqueue.

From Huma Require Import HumaDutNpcDeepRelay HumaDutRobDoneIssue HumaDutRobDoneExecute HumaDutInput
 HumaDutRetire.
From Huma Require Import HumaDutNpcDeepTagRelay HumaDutNpcDeepLifeWait HumaDutNpcDeepLifeWindow
 HumaDutRobDoneHistory HumaDutRobDoneRecovery HumaDutRobDoneLaunch HumaDutRobDoneRedirect
 HumaDutRobDonePacket HumaDutRobDoneWinner HumaDutRobDonePhysical HumaDutWbRobEdge
 HumaDutRobDoneProgress.
From Huma Require Import HumaDutArbBus HumaDutRobDoneCursor HumaDutRobDoneHead.
Module NpcDeepTagWinner.
Import RobWinner RobPacket ArbBus.
Definition label st:=bitSlice (word st 53551) 39 44.
Lemma payload d st : observed d st -> label st=Z.lor
 (if wa st then word st 236616 else 0) (if wb st then word st 236645 else 0).
Proof.
 intro H.
 destruct (selectors _ _ H) as [A [B _]].
 pose proof (gated _ _ H 53549 293 (expr pA) 53528 _ _ ltac:(vm_compute;reflexivity)
    (evaluate d st pA H validA) A) as U.
 pose proof (gated _ _ H 53550 160 (expr pB) 53545 _ _ ltac:(vm_compute;reflexivity)
    (evaluate d st pB H validB) B) as V.
 pose proof (slice d st pA 39 5 (Some (Tap 236616 5 None 849 644)) H validA ltac:(lia) ltac:(lia)
    ltac:(vm_compute;discriminate) eq_refl) as C.
 pose proof (slice d st pB 39 5 (Some (Tap 236645 5 None 849 673)) H validB ltac:(lia) ltac:(lia)
    ltac:(vm_compute;discriminate) eq_refl) as D.
 change (bitSlice (val st pA) 39 44=word st 236616) in C.
 change (bitSlice (val st pB) 39 44=word st 236645) in D.
 unfold label. rewrite (merged _ _ H _ _ U V), <- C, <- D.
 unfold bitSlice. rewrite Z.shiftr_lor,Z.land_lor_distr_l.
 destruct (wa st),(wb st);reflexivity.
Qed.
Lemma selected d st x : observed d st -> b st || a st=true ->
 (forall l, RobExecute.candidate st l=true -> target st=word st (RobIssue.feedback l) ->
            NpcDeepTagRelay.label st l=x) ->
 label st=x.
Proof.
 intros H V F. destruct (arbitration _ _ H V) as [Q Same].
 rewrite payload with (d:=d) by exact H.
 assert (A:wa st=true -> target st=word st 236636 /\ word st 236616=x).
 { intro E. assert (Y:target st=word st 236636).
   { rewrite (RobPacket.payload _ _ H),E. destruct (wb st) eqn:J;
     [rewrite (Same E eq_refl);apply Z.lor_diag|apply Z.lor_0_r]. }
   exact (conj Y (F false (proj1 (proj1 (andb_true_iff _ _) E)) Y)). }
 assert (B:wb st=true -> word st 236645=x).
 { intro E. apply (F true (proj1 (proj1 (andb_true_iff _ _) E))).
   rewrite (RobPacket.payload _ _ H),E. destruct (wa st) eqn:J;
     [rewrite (Same eq_refl E);apply Z.lor_diag|apply Z.lor_0_l]. }
 destruct (wa st),(wb st);[rewrite (proj2 (A eq_refl)),(B eq_refl);apply Z.lor_diag|
  rewrite Z.lor_0_r;exact (proj2 (A eq_refl))|rewrite Z.lor_0_l;exact (B eq_refl)|discriminate].
Qed.
End NpcDeepTagWinner.
