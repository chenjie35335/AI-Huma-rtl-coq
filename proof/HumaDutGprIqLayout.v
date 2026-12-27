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
From Huma Require Import HumaDutArbGate HumaDutExMulMask.
From Huma Require Import HumaDutGprIqMask HumaDutGprOpIqPacket HumaDutGprOpIqRoute.
Module GprIqLayout.
Import MatchTree MatchExtract GprIqMask.
Definition bases:=[236999;237362;237725;238088;238451;238814;238979;239012;239045;239078;237032;237065;237098;237131;237164;237197;237230;237263;237296;237329;237395;237428;237461;237494;237527;237560;237593;237626;237659;237692;237758;237791;237824;237857;237890;237923;237956;237989;238022;238055;238121;238154;238187;238220;238253;238286;238319;238352;238385;238418;238484;238517;238550;238583;238616;238649;238682;238715;238748;238781;238847;238880;238913;238946].
Definition base i:=nth i bases 0.
Definition regcell k:=if k<?237426 then L k 849 (Z.to_nat (k-235972))
 else if k<?238911 then L k 850 (Z.to_nat (k-237426))
 else L k 851 (Z.to_nat (k-238911)).
Definition full l w:=Tap (id l) w None (ReadZero.page l) (idx l).
Definition stored i:=
 let f:=fun n w=>Field w (full (regcell (base i+n)) w) in
 (Cat (Cat (Cat (f 5 7) (Cat (Cat (f 20 7) (f 24 7)) (Cat (f 26 7) (f 6 6)))) (Cat (Cat (Cat (f 7 3) (f 11 1)) (Cat (f 3 1) (f 17 1))) (Cat (Cat (f 21 1) (f 25 1)) (Cat (f 4 1) (f 18 1))))) (Cat (Cat (Cat (Cat (f 22 1) (f 19 1)) (Cat (f 23 1) (f 12 1))) (Cat (Cat (f 8 3) (f 9 7)) (Cat (f 10 32) (f 0 5)))) (Cat (Cat (Cat (f 1 32) (f 2 12)) (Cat (f 16 7) (f 28 6))) (Cat (Cat (f 27 1) (f 13 6)) (Cat (f 15 1) (f 14 5)))))).
Definition held st i:=contents st (stored i).
Definition ps:list nat:=[849;850;851]%nat.
Lemma cert : let f:=pages ps in forallb (fun i=>ok f (stored i)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma fields i : (i<64)%nat -> well (stored i) /\ width_of_tree (stored i)=165.
Proof.
 intro I. split;[apply (checked ps)|reflexivity].
 exact (proj1 (forallb_forall _ _) cert i (proj2 (in_seq 64 0 i) ltac:(lia))).
Qed.
Definition incoming j:=
 let p:=L (GprOpIqRoute.port j) 650 (956+j) in
 Cat (Field 42 (t p 168 126)) (Field 123 (t p 168 0)).
Lemma data j : (j<7)%nat -> well (incoming j) /\ width_of_tree (incoming j)=165.
Proof. intro J. do 7 (destruct j;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Definition signals:=[(L 17215 532 926);(L 17222 565 47);(L 17228 579 909);(L 17235 624 208);(L 17242 649 213);(L 17249 754 97);(L 17255 767 887)].
Definition put i j:=t (nth j signals (L 0 0 0)) 64 (Z.of_nat i).
Definition controls:=[(L 15896 132 831);(L 15912 163 199);(L 15991 197 283);(L 16070 250 1022);(L 16084 270 323);(L 16165 287 368)].
Definition take l i:=t (nth l controls (L 0 0 0)) 64 (Z.of_nat i).
Definition args:=[16304;16463;16623;16780;16937;17093].
Definition arg l:=nth l args 0.
End GprIqLayout.
