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
From Huma Require Import HumaDutStq HumaDutStqUpdate HumaDutStqWrite HumaDutRobDoneTally HumaDutRobDoneOffers HumaDutRobDoneSend HumaDutRobDoneHead.
From Huma Require Import HumaDutGprIqCount HumaDutGprIqCompare HumaDutGprIqSelect HumaDutGprOpIqRoute
 HumaDutGprIqOneHot HumaDutGprIqHistory HumaDutGprIqLayout HumaDutGprIqStage HumaDutGprIqOrder
 HumaDutGprIqExclusive HumaDutGprIqActive HumaDutGprIqRequest HumaDutGprIqDispatch HumaDutGprIqGrant.
From Huma Require Import HumaDutCsrPathRowReady HumaDutMatchFtqLogic.

From Huma Require Import HumaDutStqFastTypeQBWakeCsrEmpty HumaDutStqFastTypeQBWakeCsrRank
 HumaDutStqFastTypeQPlain HumaDutMatchFtqEdge.
Module StqFastTypeQBWakeCsrVacant.
Import ReadZero MatchTree MatchExtract MatchFtqBus CsrPathRowReady StqFastTypeQBWakeCsrRank.
Fixpoint segment (n i:nat) :=
 match n with
 |O=>Field 1 (GprIqLayout.full (valid (at_row i)) 1)
 |S r=>Cat (segment r (i+2^r)%nat) (segment r i)
 end.
Definition rows64:=segment 6 0.
Lemma typed_rows : well rows64.
Proof.
 apply (checked [849;850;851]%nat rows64). vm_compute;reflexivity.
Qed.
Lemma at_bit i : (i<64)%nat ->
 seek rows64 (Z.of_nat i) 1=Some (id (valid (at_row i)),0).
Proof.
 assert (A:forallb (fun i=> match seek rows64 (Z.of_nat i) 1 with
 | Some (k,o)=> (k=?id (valid (at_row i)))&&(o=?0)|None=>false end) (seq 0 64)=true)
   by (vm_compute;reflexivity).
 intro I. rewrite forallb_forall in A. specialize (A i (proj2 (in_seq 64 0 i) ltac:(lia))).
 destruct (seek _ _ _) as [[k o]|];[|discriminate]. rewrite andb_true_iff,!Z.eqb_eq in A. destruct A as [-> ->]. reflexivity.
Qed.
Lemma free d st i : observed d st -> (i<64)%nat -> live st i=false -> free_at st i=true.
Proof.
 intros H I X.
 pose proof (evaluate _ _ _ H typed_rows) as T.
 assert (G:width_of_tree rows64=64) by reflexivity. rewrite G in T.
 pose proof (wiring d st H 17257 64 521 561 (VExprBinOp VBinBAnd (expr rows64) (node 17256)) _
    ltac:(vm_compute;reflexivity) ltac:(lia)
    (clear_bits d st 64 ltac:(lia) _ (node 17256) _ _ T
      (PhysicalPc.get _ _ H 17256 64 519 507 ltac:(vm_compute;auto)))) as R.
 destruct R as [W Y].
 assert (F:good d st 64 (RV.resize 64 (node 17257)) (Z.land (MatchTree.contents st rows64) (word st 17256))).
 { split;[exact W|]. exact (Pack.resize_same d st 64 _ _ ltac:(lia) W Y). }
 pose proof (wiring d st H 17258 64 523 487 (VExprUniOp VUniNeg (RV.resize 64 (node 17257))) _
   ltac:(vm_compute;reflexivity) ltac:(lia) (invert d st 64 _ _ F)) as Q.
 unfold free_at. rewrite (same _ _ _ _ _ Q),MatchFtqEdge.invert_bit,Z.land_spec by lia.
 pose proof (proj1 (forallb_forall _ _) cert _ (@nth_In _ i rows (Row z z z z z z z) I)) as U.
 change (check (WbRobMask.cache CsrPathRowReady.ps) (at_row i)=true) in U.
 unfold check,stage in U. rewrite !andb_true_iff in U. destruct U as [[[P _] _] _].
 pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ (GprPositiveMask.width _ _ _ P))) as B.
 rewrite <- Reclaim.extract by lia.
 change (negb ((MatchExtract.cut (MatchTree.contents st rows64) (Z.of_nat i) 1=?1) && Z.testbit (word st 17256) (Z.of_nat i))=true).
 rewrite (MatchExtract.full d st rows64 (Z.of_nat i) 1 _ H typed_rows ltac:(lia) ltac:(lia)
    ltac:(rewrite G;lia) (at_bit _ I) B).
 unfold live,flag in X. rewrite X. reflexivity.
Qed.
End StqFastTypeQBWakeCsrVacant.
