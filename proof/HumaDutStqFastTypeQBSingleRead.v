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
From Huma Require Import HumaDutStqFastTypeQBSingleReady.
From Huma Require Import HumaDutStqFastTypeQBWidthSelect HumaDutStqFastTypeQBWidthOneHot HumaDutStqFastTypeAmoIssue HumaDutStqFastTypeAmoTree.
Module StqFastTypeQBSingleRead.
Import ReadZero MatchTree MatchExtract MatchFtqBus StqFastTypeQBSingleReady.
Definition ps:=[5;118]%nat.
Definition left:=(Cat (Cat (Cat (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 31182 118 154) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 31126 118 153) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 31070 118 152) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 31012 118 151) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30955 118 150) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30899 118 149) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30843 118 148) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30785 118 147) 1))))) (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30728 118 146) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30672 118 145) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30615 118 144) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30558 118 143) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30501 118 142) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30443 118 141) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30385 118 140) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30327 118 139) 1)))))) (Cat (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30268 118 138) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30209 118 137) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30151 118 136) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30093 118 135) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30035 118 134) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29979 118 133) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29923 118 132) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29866 118 131) 1))))) (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29809 118 130) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29752 118 129) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29696 118 128) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29639 118 127) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29582 118 126) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29525 118 125) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29468 118 124) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29412 118 123) 1))))))) (Cat (Cat (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29355 118 122) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29297 118 121) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29241 118 120) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29185 118 119) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29128 118 118) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29070 118 117) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29014 118 116) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28958 118 115) 1))))) (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28900 118 114) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28841 118 113) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28783 118 112) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28725 118 111) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28666 118 110) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28607 118 109) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28549 118 108) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28492 118 107) 1)))))) (Cat (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28434 118 106) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28377 118 105) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28320 118 104) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28263 118 103) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28207 118 102) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28151 118 101) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28094 118 100) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28038 118 99) 1))))) (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 27982 118 98) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 27925 118 97) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 27867 118 96) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 27811 118 95) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 27755 118 94) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 27697 118 93) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 27640 118 92) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 27584 118 91) 1)))))))).
Definition right:=(Cat (Cat (Cat (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 31184 5 652) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 31127 5 648) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 31071 5 644) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 31014 5 640) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30956 5 636) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30900 5 632) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30844 5 628) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30786 5 624) 1))))) (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30729 5 620) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30673 5 616) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30617 5 612) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30559 5 608) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30502 5 604) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30445 5 600) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30387 5 596) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30328 5 592) 1)))))) (Cat (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30269 5 588) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30210 5 584) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30152 5 580) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30094 5 576) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 30037 5 572) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29980 5 568) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29924 5 564) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29868 5 560) 1))))) (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29810 5 556) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29753 5 552) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29697 5 548) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29640 5 544) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29583 5 540) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29526 5 536) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29470 5 532) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29413 5 528) 1))))))) (Cat (Cat (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29356 5 524) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29299 5 520) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29242 5 516) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29186 5 512) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29129 5 508) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29071 5 504) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 29015 5 500) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28959 5 496) 1))))) (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28901 5 492) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28842 5 488) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28784 5 484) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28726 5 480) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28667 5 476) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28608 5 472) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28550 5 468) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28493 5 464) 1)))))) (Cat (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28436 5 460) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28378 5 456) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28321 5 452) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28265 5 448) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28208 5 444) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28152 5 440) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28096 5 436) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 28039 5 432) 1))))) (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 27983 5 428) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 27926 5 424) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 27869 5 420) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 27812 5 416) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 27756 5 412) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 27699 5 408) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 27641 5 404) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 27585 5 400) 1)))))))).
Lemma proper : let f:=pages ps in ok f left && ok f right=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wiring_ready : drives (L 26963 121 197) 64 (VExprBinOp VBinBAnd (expr left) (expr right)).
Proof. vm_compute;reflexivity. Qed.
Lemma at_bit i : (i<64)%nat ->
 seek left (Z.of_nat i) 1=Some (id (ready (at_row i)),0).
Proof. intro I. do 64 (destruct i;[reflexivity|]);lia. Qed.
Definition mask l:=nth l [(ReadZero.L 26929 0 269);(ReadZero.L 26945 156 1007);(ReadZero.L 26964 190 541)] (L 0 0 0).
Lemma row_mask l : (l<3)%nat -> atwidth (mask l) 64 /\
 drives (StqFastTypeQBWidthOneHot.source l) 64
  (VExprBinOp VBinBAnd (node 26963) (op (mask l))).
Proof. intro I. do 3 (destruct l;[vm_compute;repeat split|]);lia. Qed.
Import StqFastTypeQBWidthSelect.
Theorem current d st l i : observed d st -> (l<3)%nat -> (i<64)%nat ->
 StqFastTypeAmoTree.route st (StqFastTypeAmoIssue.ports l) i -> live st i=true.
Proof.
 intros H L0 I R0.
 pose proof (StqFastTypeQBWidthSelect.selected st (sel l) _ i ltac:(apply Nat2Z.is_nonneg) (read_masks _ L0) R0) as T.
 unfold sel in T. cbn [fst snd] in T.
 rewrite (StqFastTypeQBWidthOneHot.data _ _ _ H L0),Z.land_spec in T by lia.
 apply andb_true_iff in T as [T _].
 destruct (proj1 (andb_true_iff _ _) proper) as [X Y].
 pose proof (checked _ _ X) as A. pose proof (checked _ _ Y) as B.
 pose proof (wiring _ _ H _ _ _ _ _ _ wiring_ready ltac:(lia)
   (clear_bits d st 64 ltac:(lia) _ _ _ _ (evaluate _ _ _ H A) (evaluate _ _ _ H B))) as E.
 destruct (row_mask l L0) as [P V].
 pose proof (wiring _ _ H _ _ _ _ _ _ V ltac:(lia)
    (clear_bits d st 64 ltac:(lia) _ (op (mask l)) _ _ E (PhysicalPc.get _ _ H _ _ _ _ P))) as R.
 rewrite (same _ _ _ _ _ R),!Z.land_spec in T.
 apply andb_true_iff in T as [T _]. apply andb_true_iff in T as [T _].
 pose proof (proj1 (forallb_forall _ _) cert _ (@nth_In _ i rows (Row z z z z z z z) I)) as U.
 change (check (WbRobMask.cache StqFastTypeQBSingleReady.ps) (at_row i)=true) in U.
 unfold check,stage in U. rewrite !andb_true_iff in U. destruct U as [_ [_ Q]].
 pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ (GprPositiveMask.extract _ _ _ _ Q)))) as W.
 rewrite <- Reclaim.extract in T by lia.
 exact (eligible _ _ i H I (eq_trans (f_equal (fun x=>x=?1)
  (eq_sym (MatchExtract.full d st left (Z.of_nat i) 1 _ H A ltac:(lia) ltac:(lia)
    ltac:(change (Z.of_nat i+1<=64);lia) (at_bit _ I) W))) T)).
Qed.
End StqFastTypeQBSingleRead.
