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
From Huma Require Import HumaDutNpcDeepBackLeast HumaDutNpcDeepLdIqOneHot HumaDutNpcDeepLdIqLayout HumaDutNpcDeepLdIqLayout HumaDutRobDoneExecute.
From Huma Require Import HumaDutNpcDeepLdIqStage.
From Huma Require Import HumaDutNpcDeepLdIqReady.
Module NpcDeepLdIqCurrent.
Import ReadZero MatchTree MatchExtract MatchFtqBus NpcDeepLdIqReady.
Definition ps:=[5;118]%nat.
Definition left:=(Cat (Cat (Cat (Cat (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 26846 118 89) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 26786 118 88) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 26725 118 87) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 26664 118 86) 1))))
 (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 26602 118 85) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 26541 118 84) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 26480 118 83) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 26420 118 82) 1)))))
 (Cat (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 26359 118 81) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 26299 118 80) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 26238 118 79) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 26177 118 78) 1))))
 (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 26115 118 77) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 26055 118 76) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 25994 118 75) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 25931 118 74) 1))))))
 (Cat (Cat (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 25868 118 73) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 25805 118 72) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 25743 118 71) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 25680 118 70) 1))))
 (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 25617 118 69) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 25554 118 68) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 25493 118 67) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 25432 118 66) 1)))))
 (Cat (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 25370 118 65) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 25310 118 64) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 25249 118 63) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 25188 118 62) 1))))
 (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 25126 118 61) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 25066 118 60) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 25003 118 59) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 24942 118 58) 1)))))))
 (Cat (Cat (Cat (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 24881 118 57) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 24821 118 56) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 24759 118 55) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 24698 118 54) 1))))
 (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 24636 118 53) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 24576 118 52) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 24515 118 51) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 24455 118 50) 1)))))
 (Cat (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 24392 118 49) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 24330 118 48) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 24268 118 47) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 24204 118 46) 1))))
 (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 24141 118 45) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 24079 118 44) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 24017 118 43) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 23955 118 42) 1))))))
 (Cat (Cat (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 23893 118 41) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 23833 118 40) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 23771 118 39) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 23710 118 38) 1))))
 (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 23649 118 37) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 23589 118 36) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 23527 118 35) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 23466 118 34) 1)))))
 (Cat (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 23405 118 33) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 23345 118 32) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 23283 118 31) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 23222 118 30) 1))))
 (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 23161 118 29) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 23101 118 28) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 23039 118 27) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 22978 118 26) 1)))))))).
Definition right:=(Cat (Cat (Cat (Cat (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 26848 5 395) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 26787 5 391) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 26727 5 387) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 26665 5 383) 1))))
 (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 26604 5 379) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 26542 5 375) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 26482 5 371) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 26421 5 367) 1)))))
 (Cat (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 26361 5 363) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 26300 5 359) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 26240 5 355) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 26178 5 351) 1))))
 (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 26117 5 347) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 26056 5 343) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 25996 5 339) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 25932 5 335) 1))))))
 (Cat (Cat (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 25869 5 331) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 25807 5 327) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 25745 5 323) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 25681 5 319) 1))))
 (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 25618 5 315) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 25555 5 311) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 25495 5 307) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 25433 5 303) 1)))))
 (Cat (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 25372 5 299) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 25311 5 295) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 25251 5 291) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 25189 5 287) 1))))
 (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 25128 5 283) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 25067 5 279) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 25007 5 275) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 24943 5 271) 1)))))))
 (Cat (Cat (Cat (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 24883 5 267) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 24822 5 263) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 24761 5 259) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 24699 5 255) 1))))
 (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 24638 5 251) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 24577 5 247) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 24517 5 243) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 24456 5 239) 1)))))
 (Cat (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 24394 5 235) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 24331 5 231) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 24269 5 227) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 24206 5 223) 1))))
 (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 24143 5 219) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 24080 5 215) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 24018 5 211) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 23956 5 207) 1))))))
 (Cat (Cat (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 23895 5 203) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 23834 5 199) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 23774 5 195) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 23711 5 191) 1))))
 (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 23651 5 187) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 23590 5 183) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 23529 5 179) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 23467 5 175) 1)))))
 (Cat (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 23407 5 171) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 23346 5 167) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 23285 5 163) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 23223 5 159) 1))))
 (Cat (Cat (Field 1 (NpcDeepLdIqLayout.full (L 23163 5 155) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 23102 5 151) 1)))
 (Cat (Field 1 (NpcDeepLdIqLayout.full (L 23041 5 147) 1))
 (Field 1 (NpcDeepLdIqLayout.full (L 22979 5 143) 1)))))))).

Lemma proper : let f:=pages ps in ok f left && ok f right=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wiring_ready : drives (L 22154 121 195) 64 (VExprBinOp VBinBAnd (expr left) (expr right)).
Proof. vm_compute;reflexivity. Qed.
Lemma at_bit i : (i<64)%nat ->
 seek left (Z.of_nat i) 1=Some (id (ready (at_row i)),0).
Proof. intro I. do 64 (destruct i;[reflexivity|]);lia. Qed.
Definition mask l:=nth l [(L 22155 218 229);(L 22139 190 537);(L 22124 156 1004);(L 26929 0 269)] (L 0 0 0).
Lemma row_mask l : (l<4)%nat -> atwidth (mask l) 64 /\
 drives (NpcDeepLdIqOneHot.source l) 64
  (VExprBinOp VBinBAnd (node 22154) (op (mask l))).
Proof. intro L0. do 4 (destruct l;[vm_compute;repeat split|]);lia. Qed.
Theorem current d st l i : observed d st -> (l<4)%nat -> (i<64)%nat ->
 pick st 1 (NpcDeepLdIqLayout.take l i)=1 -> live st i=true.
Proof.
 intros H L0 I T. apply Z.eqb_eq in T.
 set (n:=l).
 change ((bitSlice (word st (id (NpcDeepLdIqOneHot.out n))) (Z.of_nat i) (Z.of_nat i+1)=?1)=true) in T.
 unfold n in T. rewrite Reclaim.extract,(NpcDeepLdIqOneHot.data _ _ _ H L0),Z.land_spec in T by lia.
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
 change (check (WbRobMask.cache NpcDeepLdIqReady.ps) (at_row i)=true) in U.
 unfold check,stage in U. rewrite !andb_true_iff in U. destruct U as [_ [_ Q]].
 pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ (GprPositiveMask.extract _ _ _ _ Q)))) as W.
 rewrite <- Reclaim.extract in T by lia.
 exact (eligible _ _ i H I (eq_trans (f_equal (fun x=>x=?1)
  (eq_sym (MatchExtract.full d st left (Z.of_nat i) 1 _ H A ltac:(lia) ltac:(lia)
    ltac:(change (Z.of_nat i+1<=64);lia) (at_bit _ I) W))) T)).
Qed.
End NpcDeepLdIqCurrent.
