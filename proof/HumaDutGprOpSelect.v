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
Module GprOpSelect.
Record pins:=Pins {
 ty:link; result:link; aux:link;
 k0:link; k1:link; k2:link; k3:link; k4:link; k5:link; k6:link; k7:link; k8:link; k9:link; k10:link; k11:link }.
Definition ports:=[
 Pins (L 235518 848 877) (L 276582 17 340) (L 366440 1 1836)
   (L 276595 2 426) (L 276594 2 425) (L 276593 2 424) (L 276592 2 423) (L 276591 2 422) (L 276590 2 421) (L 276589 2 420) (L 276587 2 419) (L 276586 2 418) (L 276585 2 417) (L 276584 2 416) (L 276583 2 415);
 Pins (L 235553 848 912) (L 276517 18 30) (L 366433 1 1829)
   (L 276529 2 641) (L 276528 2 640) (L 276527 2 639) (L 276526 2 638) (L 276525 2 637) (L 276524 2 636) (L 276523 2 635) (L 276522 2 634) (L 276521 2 633) (L 276520 2 632) (L 276519 2 631) (L 276518 2 630);
 Pins (L 235588 848 947) (L 276453 18 138) (L 366428 1 1824)
   (L 276466 2 862) (L 276465 2 861) (L 276464 2 860) (L 276463 2 859) (L 276462 2 858) (L 276461 2 857) (L 276460 2 856) (L 276459 2 855) (L 276457 2 854) (L 276456 2 853) (L 276455 2 852) (L 276454 2 851);
 Pins (L 235623 848 982) (L 276393 19 39) (L 366420 1 1816)
   (L 276405 2 1089) (L 276404 2 1088) (L 276403 2 1087) (L 276402 2 1086) (L 276401 2 1085) (L 276400 2 1084) (L 276399 2 1083) (L 276398 2 1082) (L 276397 2 1081) (L 276396 2 1080) (L 276395 2 1079) (L 276394 2 1078);
 Pins (L 235658 848 1017) (L 276332 19 147) (L 366412 1 1808)
   (L 276344 2 1322) (L 276343 2 1321) (L 276342 2 1320) (L 276341 2 1319) (L 276340 2 1318) (L 276339 2 1317) (L 276338 2 1316) (L 276337 2 1315) (L 276336 2 1314) (L 276335 2 1313) (L 276334 2 1312) (L 276333 2 1311);
 Pins (L 235693 848 1052) (L 276270 20 54) (L 366407 1 1803)
   (L 276282 3 161) (L 276281 3 160) (L 276280 3 159) (L 276279 3 158) (L 276278 3 157) (L 276277 3 156) (L 276276 3 155) (L 276275 3 154) (L 276274 3 153) (L 276273 3 152) (L 276272 3 151) (L 276271 3 150);
 Pins (L 235728 848 1087) (L 276223 20 162) (L 366401 1 1797)
   (L 276235 3 406) (L 276234 3 405) (L 276233 3 404) (L 276232 3 403) (L 276231 3 402) (L 276230 3 401) (L 276229 3 400) (L 276228 3 399) (L 276227 3 398) (L 276226 3 397) (L 276225 3 396) (L 276224 3 395);
 Pins (L 235763 848 1122) (L 276165 21 67) (L 366395 1 1791)
   (L 276177 3 654) (L 276176 3 653) (L 276175 3 652) (L 276174 3 651) (L 276173 3 650) (L 276172 3 649) (L 276171 3 648) (L 276170 3 647) (L 276169 3 646) (L 276168 3 645) (L 276167 3 644) (L 276166 3 643)].
Definition port i:=nth i ports (hd (Pins (L 256327 863 245) (L 256327 863 245) (L 256327 863 245) (L 256327 863 245) (L 256327 863 245) (L 256327 863 245) (L 256327 863 245) (L 256327 863 245) (L 256327 863 245) (L 256327 863 245) (L 256327 863 245) (L 256327 863 245) (L 256327 863 245) (L 256327 863 245) (L 256327 863 245)) ports).
Definition choice p:=(join 12 8 (join 4 2 (join 2 1 (op (k0 p)) (op (k1 p))) (join 2 1 (op (k2 p)) (op (k3 p)))) (join 8 4 (join 4 2 (join 2 1 (op (k4 p)) (op (k5 p))) (join 2 1 (op (k6 p)) (op (k7 p)))) (join 4 2 (join 2 1 (op (k8 p)) (op (k9 p))) (join 2 1 (op (k10 p)) (op (k11 p)))))).
Definition tree p :=
 let q:=choice p in let pickbit n:=VExprPriSelectConstRange q (RV.num n) (RV.num n) in
 VExprCond (VExprBinOp VBinBAnd q (VExprBinOp VBinSub q (RV.lit 12 1))) (op (aux p))
 (VExprCond (pickbit 11) (RV.lit 5 14) (VExprCond (pickbit 10) (RV.lit 5 15) (VExprCond (pickbit 9) (RV.lit 5 6) (VExprCond (pickbit 8) (RV.lit 5 7) (VExprCond (pickbit 7) (RV.lit 5 8) (VExprCond (pickbit 6) (RV.lit 5 12) (VExprCond (pickbit 5) (RV.lit 5 13) (VExprCond (pickbit 4) (RV.lit 5 10) (VExprCond (pickbit 3) (RV.lit 5 11) (VExprCond (pickbit 2) (RV.lit 5 9) (VExprCond (pickbit 1) (RV.lit 5 16) (VExprCond (pickbit 0) (RV.lit 5 20) (RV.lit 5 1))))))))))))).
Definition eq3 p l c:=drives l 1 (VExprBinOp VBinEq (op (ty p)) (RV.lit 5 c)).
Definition verified p:=
 atwidth (ty p) 5 /\ input_at (id (aux p)) (ReadZero.page (aux p)) (idx (aux p)) /\
 drives (result p) 5 (tree p) /\
 eq3 p (k0 p) 16 /\
 eq3 p (k1 p) 17 /\
 eq3 p (k2 p) 7 /\
 eq3 p (k3 p) 8 /\
 eq3 p (k4 p) 9 /\
 eq3 p (k5 p) 14 /\
 eq3 p (k6 p) 15 /\
 eq3 p (k7 p) 12 /\
 eq3 p (k8 p) 13 /\
 eq3 p (k9 p) 10 /\
 eq3 p (k10 p) 11 /\
 eq3 p (k11 p) 19.
Lemma each i : (i<8)%nat -> verified (port i).
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
End GprOpSelect.
