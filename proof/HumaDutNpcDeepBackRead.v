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
From Huma Require Import HumaDutNpcDeepBackReady.
Module NpcDeepBackRead.
Import ReadZero MatchTree MatchExtract MatchFtqBus NpcDeepBackReady.
Definition ps:=[23;118]%nat.
Definition left:=(Cat (Cat (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (L 34739 118 204) 1)) (Field 1 (NpcDeepIqLayout.full (L 34678 118 203) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (L 34617 118 202) 1)) (Field 1 (NpcDeepIqLayout.full (L 34557 118 201) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (L 34496 118 200) 1)) (Field 1 (NpcDeepIqLayout.full (L 34437 118 199) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (L 34378 118 198) 1)) (Field 1 (NpcDeepIqLayout.full (L 34317 118 197) 1))))) (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (L 34257 118 196) 1)) (Field 1 (NpcDeepIqLayout.full (L 34197 118 195) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (L 34138 118 194) 1)) (Field 1 (NpcDeepIqLayout.full (L 34078 118 193) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (L 34017 118 192) 1)) (Field 1 (NpcDeepIqLayout.full (L 33957 118 191) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (L 33897 118 190) 1)) (Field 1 (NpcDeepIqLayout.full (L 33838 118 189) 1)))))) (Cat (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (L 33779 118 188) 1)) (Field 1 (NpcDeepIqLayout.full (L 33719 118 187) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (L 33660 118 186) 1)) (Field 1 (NpcDeepIqLayout.full (L 33600 118 185) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (L 33540 118 184) 1)) (Field 1 (NpcDeepIqLayout.full (L 33479 118 183) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (L 33418 118 182) 1)) (Field 1 (NpcDeepIqLayout.full (L 33357 118 181) 1))))) (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (L 33295 118 180) 1)) (Field 1 (NpcDeepIqLayout.full (L 33233 118 179) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (L 33172 118 178) 1)) (Field 1 (NpcDeepIqLayout.full (L 33109 118 177) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (L 33048 118 176) 1)) (Field 1 (NpcDeepIqLayout.full (L 32988 118 175) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (L 32929 118 174) 1)) (Field 1 (NpcDeepIqLayout.full (L 32869 118 173) 1))))))).
Definition right:=(Cat (Cat (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (L 32523 23 697) 1)) (Field 1 (NpcDeepIqLayout.full (L 32522 23 693) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (L 32521 23 689) 1)) (Field 1 (NpcDeepIqLayout.full (L 32520 23 685) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (L 32519 23 681) 1)) (Field 1 (NpcDeepIqLayout.full (L 32517 23 677) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (L 32516 23 673) 1)) (Field 1 (NpcDeepIqLayout.full (L 32515 23 669) 1))))) (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (L 32514 23 665) 1)) (Field 1 (NpcDeepIqLayout.full (L 32513 23 661) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (L 32512 23 657) 1)) (Field 1 (NpcDeepIqLayout.full (L 32511 23 653) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (L 32510 23 649) 1)) (Field 1 (NpcDeepIqLayout.full (L 32509 23 645) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (L 32508 23 641) 1)) (Field 1 (NpcDeepIqLayout.full (L 32506 23 637) 1)))))) (Cat (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (L 32505 23 633) 1)) (Field 1 (NpcDeepIqLayout.full (L 32504 23 629) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (L 32503 23 625) 1)) (Field 1 (NpcDeepIqLayout.full (L 32502 23 621) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (L 32501 23 617) 1)) (Field 1 (NpcDeepIqLayout.full (L 32500 23 613) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (L 32499 23 609) 1)) (Field 1 (NpcDeepIqLayout.full (L 32498 23 605) 1))))) (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (L 32497 23 601) 1)) (Field 1 (NpcDeepIqLayout.full (L 32495 23 597) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (L 32494 23 593) 1)) (Field 1 (NpcDeepIqLayout.full (L 32493 23 589) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (L 32492 23 585) 1)) (Field 1 (NpcDeepIqLayout.full (L 32491 23 581) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (L 32490 23 577) 1)) (Field 1 (NpcDeepIqLayout.full (L 32489 23 573) 1))))))).

Lemma proper : let f:=pages ps in ok f left && ok f right=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wiring_ready : drives (L 32524 121 201) 32 (VExprBinOp VBinBAnd (expr left) (expr right)).
Proof. vm_compute;reflexivity. Qed.
Lemma at_bit i : (i<32)%nat ->
 seek left (Z.of_nat i) 1=Some (id (ready (at_row i)),0).
Proof. intro I. do 32 (destruct i;[reflexivity|]);lia. Qed.
Definition mask (l:bool):=if l then L 32525 156 1013 else L 32481 0 271.
Lemma row_mask l : atwidth (mask l) 32 /\
 drives (NpcDeepPickOneHot.source (NpcDeepIqHistory.idx l)) 32
  (VExprBinOp VBinBAnd (node 32524) (op (mask l))).
Proof. destruct l;vm_compute;repeat split. Qed.
Theorem current d st l i : observed d st -> (i<32)%nat ->
 pick st 1 (NpcDeepIqLayout.take (NpcDeepIqHistory.idx l) i)=1 -> live st i=true.
Proof.
 intros H I T. apply Z.eqb_eq in T.
 set (n:=NpcDeepIqHistory.idx l).
 change ((bitSlice (word st (id (NpcDeepPickOneHot.out n))) (Z.of_nat i) (Z.of_nat i+1)=?1)=true) in T.
 unfold n in T. rewrite Reclaim.extract,(NpcDeepPickOneHot.data _ _ _ H (NpcDeepIqHistory.idxBound l)),Z.land_spec in T by lia.
 apply andb_true_iff in T as [T _].
 destruct (proj1 (andb_true_iff _ _) proper) as [X Y].
 pose proof (checked _ _ X) as A. pose proof (checked _ _ Y) as B.
 pose proof (wiring _ _ H _ _ _ _ _ _ wiring_ready ltac:(lia)
   (clear_bits d st 32 ltac:(lia) _ _ _ _ (evaluate _ _ _ H A) (evaluate _ _ _ H B))) as E.
 destruct (row_mask l) as [P V].
 pose proof (wiring _ _ H _ _ _ _ _ _ V ltac:(lia)
    (clear_bits d st 32 ltac:(lia) _ (op (mask l)) _ _ E (PhysicalPc.get _ _ H _ _ _ _ P))) as R.
 rewrite (same _ _ _ _ _ R),!Z.land_spec in T.
 apply andb_true_iff in T as [T _]. apply andb_true_iff in T as [T _].
 pose proof (proj1 (forallb_forall _ _) cert _ (@nth_In _ i rows (Row z z z z z z z) I)) as U.
 change (check (WbRobMask.cache NpcDeepBackReady.ps) (at_row i)=true) in U.
 unfold check,stage in U. rewrite !andb_true_iff in U. destruct U as [_ [_ Q]].
 pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ (GprPositiveMask.extract _ _ _ _ Q)))) as W.
 rewrite <- Reclaim.extract in T by lia.
 exact (eligible _ _ i H I (eq_trans (f_equal (fun x=>x=?1)
  (eq_sym (MatchExtract.full d st left (Z.of_nat i) 1 _ H A ltac:(lia) ltac:(lia)
    ltac:(change (Z.of_nat i+1<=32);lia) (at_bit _ I) W))) T)).
Qed.
End NpcDeepBackRead.
