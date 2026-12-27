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
From Huma Require Import HumaDutGprOriginCommit HumaDutSqNextReplay HumaDutSqNextDispatch
 HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutMatchPipeEdge HumaDutMatchRoutes HumaDutMatchPath
 HumaDutMatchMux HumaDutMatchReplay HumaDutWbRobRest HumaDutWbRobCapture HumaDutStq
 HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutStqFastTypeTree HumaDutStqFastTypeGate.
From Huma Require Import HumaDutStqFastTypePins.
From Huma Require Import HumaDutGprPermitTree HumaDutGprPermitPins HumaDutGprPositivePins HumaDutGprPositiveMask HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprLastKind HumaDutGprLastImmVector HumaDutGprPositiveBit.
Module GprLastImmPins.
Import StqFastTypeTree StqFastTypeGate GprPositivePins MatchTree MatchExtract.
Record pins:=Pins {
 csr:link; s1:link; t1:link; a:link; e:link; s2:link; t2:link; b:link; h:link;
 any:link; invalid:link; muxed:link; csr_imm:link; out:link; accept:link; all:MatchTree.tree }.
Definition links := [
  Pins (L 132832 394 16) (L 133122 400 64) (L 133111 394 38) (L 133380 407 10) (L 133371 403 424) (L 133133 403 427) (L 133128 400 65) (L 133513 419 150) (L 133512 417 261) (L 133909 424 76) (L 133911 427 775) (L 134784 506 147) (L 133112 400 63) (L 135136 508 791) (L 135094 394 77)
   (Cat (Field 1 (Tap 133907 1 None 403 457)) (Cat (Cat (Cat (Cat (Cat (Field 1 (Tap 133888 1 None 403 456)) (Field 1 (Tap 133847 1 None 400 95))) (Cat (Field 1 (Tap 133833 1 None 400 94)) (Field 1 (Tap 133813 1 None 403 451)))) (Cat (Cat (Field 1 (Tap 133769 1 None 400 92)) (Field 1 (Tap 133746 1 None 400 91))) (Cat (Field 1 (Tap 133730 1 None 400 90)) (Zero 7)))) (Cat (Cat (Cat (Field 1 (Tap 133537 1 None 400 87)) (Field 1 (Tap 133524 1 None 400 86))) (Cat (Field 1 (Tap 133513 1 None 419 150)) (Field 1 (Tap 133464 1 None 407 20)))) (Cat (Cat (Field 1 (Tap 133449 1 None 407 18)) (Field 1 (Tap 133447 1 None 407 17))) (Cat (Field 1 (Tap 133431 1 None 407 16)) (Field 1 (Tap 133411 1 None 407 15)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 133393 1 None 407 14)) (Field 1 (Tap 133380 1 None 407 10))) (Cat (Field 1 (Tap 133359 1 None 403 426)) (Field 1 (Tap 133350 1 None 400 85)))) (Cat (Cat (Field 1 (Tap 133329 1 None 400 84)) (Field 1 (Tap 133307 1 None 403 444))) (Cat (Field 1 (Tap 133289 1 None 403 443)) (Field 1 (Tap 133253 1 None 400 88))))) (Cat (Cat (Cat (Field 1 (Tap 133230 1 None 394 53)) (Field 1 (Tap 133221 1 None 394 52))) (Cat (Field 1 (Tap 133211 1 None 394 51)) (Field 1 (Tap 133205 1 None 394 50)))) (Cat (Cat (Field 1 (Tap 133196 1 None 394 49)) (Field 1 (Tap 133187 1 None 394 48))) (Cat (Field 1 (Tap 133186 1 None 394 47)) (Field 1 (Tap 133185 1 None 394 46))))))));
  Pins (L 135364 394 78) (L 135622 400 104) (L 135600 394 100) (L 135942 407 34) (L 135932 403 458) (L 135627 403 461) (L 135626 400 105) (L 136014 419 153) (L 136008 417 264) (L 136409 424 81) (L 136410 427 778) (L 137283 506 171) (L 135612 400 103) (L 137640 508 800) (L 137619 394 139)
   (Cat (Field 1 (Tap 136401 1 None 403 491)) (Cat (Cat (Cat (Cat (Cat (Field 1 (Tap 136372 1 None 403 490)) (Field 1 (Tap 136361 1 None 401 25))) (Cat (Field 1 (Tap 136350 1 None 401 24)) (Field 1 (Tap 136347 1 None 403 485)))) (Cat (Cat (Field 1 (Tap 136328 1 None 401 22)) (Field 1 (Tap 136305 1 None 401 21))) (Cat (Field 1 (Tap 136280 1 None 401 20)) (Zero 7)))) (Cat (Cat (Cat (Field 1 (Tap 136031 1 None 401 17)) (Field 1 (Tap 136026 1 None 401 16))) (Cat (Field 1 (Tap 136014 1 None 419 153)) (Field 1 (Tap 135978 1 None 407 44)))) (Cat (Cat (Field 1 (Tap 135976 1 None 407 42)) (Field 1 (Tap 135966 1 None 407 41))) (Cat (Field 1 (Tap 135965 1 None 407 40)) (Field 1 (Tap 135954 1 None 407 39)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 135953 1 None 407 38)) (Field 1 (Tap 135942 1 None 407 34))) (Cat (Field 1 (Tap 135918 1 None 403 460)) (Field 1 (Tap 135900 1 None 401 15)))) (Cat (Cat (Field 1 (Tap 135884 1 None 401 14)) (Field 1 (Tap 135847 1 None 403 478))) (Cat (Field 1 (Tap 135811 1 None 403 477)) (Field 1 (Tap 135777 1 None 401 18))))) (Cat (Cat (Cat (Field 1 (Tap 135761 1 None 394 115)) (Field 1 (Tap 135752 1 None 394 114))) (Cat (Field 1 (Tap 135749 1 None 394 113)) (Field 1 (Tap 135738 1 None 394 112)))) (Cat (Cat (Field 1 (Tap 135728 1 None 394 111)) (Field 1 (Tap 135716 1 None 394 110))) (Cat (Field 1 (Tap 135701 1 None 394 109)) (Field 1 (Tap 135683 1 None 394 108))))))));
  Pins (L 137906 394 140) (L 138105 401 34) (L 138085 394 162) (L 138429 407 58) (L 138428 403 492) (L 138117 403 495) (L 138114 401 35) (L 138495 419 156) (L 138487 417 267) (L 138895 424 86) (L 138897 427 781) (L 139771 506 195) (L 138094 401 33) (L 140129 509 5) (L 140118 394 201)
   (Cat (Field 1 (Tap 138884 1 None 403 525)) (Cat (Cat (Cat (Cat (Cat (Field 1 (Tap 138865 1 None 403 524)) (Field 1 (Tap 138856 1 None 401 65))) (Cat (Field 1 (Tap 138852 1 None 401 64)) (Field 1 (Tap 138843 1 None 403 519)))) (Cat (Cat (Field 1 (Tap 138813 1 None 401 62)) (Field 1 (Tap 138808 1 None 401 61))) (Cat (Field 1 (Tap 138802 1 None 401 60)) (Zero 7)))) (Cat (Cat (Cat (Field 1 (Tap 138527 1 None 401 57)) (Field 1 (Tap 138510 1 None 401 56))) (Cat (Field 1 (Tap 138495 1 None 419 156)) (Field 1 (Tap 138471 1 None 407 68)))) (Cat (Cat (Field 1 (Tap 138469 1 None 407 66)) (Field 1 (Tap 138466 1 None 407 65))) (Cat (Field 1 (Tap 138459 1 None 407 64)) (Field 1 (Tap 138454 1 None 407 63)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 138441 1 None 407 62)) (Field 1 (Tap 138429 1 None 407 58))) (Cat (Field 1 (Tap 138423 1 None 403 494)) (Field 1 (Tap 138419 1 None 401 55)))) (Cat (Cat (Field 1 (Tap 138406 1 None 401 54)) (Field 1 (Tap 138395 1 None 403 512))) (Cat (Field 1 (Tap 138369 1 None 403 511)) (Field 1 (Tap 138335 1 None 401 58))))) (Cat (Cat (Cat (Field 1 (Tap 138304 1 None 394 177)) (Field 1 (Tap 138285 1 None 394 176))) (Cat (Field 1 (Tap 138271 1 None 394 175)) (Field 1 (Tap 138258 1 None 394 174)))) (Cat (Cat (Field 1 (Tap 138245 1 None 394 173)) (Field 1 (Tap 138234 1 None 394 172))) (Cat (Field 1 (Tap 138221 1 None 394 171)) (Field 1 (Tap 138217 1 None 394 170))))))));
  Pins (L 140445 394 202) (L 140637 401 74) (L 140617 394 224) (L 140916 407 82) (L 140915 403 526) (L 140651 403 529) (L 140643 401 75) (L 141025 419 159) (L 141023 417 270) (L 141424 424 91) (L 141428 427 784) (L 142301 506 219) (L 140626 401 73) (L 142641 509 14) (L 142601 394 263)
   (Cat (Field 1 (Tap 141420 1 None 403 559)) (Cat (Cat (Cat (Cat (Cat (Field 1 (Tap 141393 1 None 403 558)) (Field 1 (Tap 141351 1 None 401 105))) (Cat (Field 1 (Tap 141338 1 None 401 104)) (Field 1 (Tap 141324 1 None 403 553)))) (Cat (Cat (Field 1 (Tap 141305 1 None 401 102)) (Field 1 (Tap 141296 1 None 401 101))) (Cat (Field 1 (Tap 141294 1 None 401 100)) (Zero 7)))) (Cat (Cat (Cat (Field 1 (Tap 141062 1 None 401 97)) (Field 1 (Tap 141038 1 None 401 96))) (Cat (Field 1 (Tap 141025 1 None 419 159)) (Field 1 (Tap 140968 1 None 407 92)))) (Cat (Cat (Field 1 (Tap 140959 1 None 407 90)) (Field 1 (Tap 140950 1 None 407 89))) (Cat (Field 1 (Tap 140943 1 None 407 88)) (Field 1 (Tap 140936 1 None 407 87)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 140927 1 None 407 86)) (Field 1 (Tap 140916 1 None 407 82))) (Cat (Field 1 (Tap 140914 1 None 403 528)) (Field 1 (Tap 140913 1 None 401 95)))) (Cat (Cat (Field 1 (Tap 140907 1 None 401 94)) (Field 1 (Tap 140892 1 None 403 546))) (Cat (Field 1 (Tap 140869 1 None 403 545)) (Field 1 (Tap 140853 1 None 401 98))))) (Cat (Cat (Cat (Field 1 (Tap 140844 1 None 394 239)) (Field 1 (Tap 140842 1 None 394 238))) (Cat (Field 1 (Tap 140833 1 None 394 237)) (Field 1 (Tap 140818 1 None 394 236)))) (Cat (Cat (Field 1 (Tap 140800 1 None 394 235)) (Field 1 (Tap 140785 1 None 394 234))) (Cat (Field 1 (Tap 140780 1 None 394 233)) (Field 1 (Tap 140770 1 None 394 232))))))));
  Pins (L 142942 394 264) (L 143165 401 114) (L 143133 394 286) (L 143446 407 106) (L 143438 403 560) (L 143194 403 563) (L 143184 401 115) (L 143547 419 162) (L 143539 417 273) (L 143957 424 96) (L 143967 427 787) (L 144840 506 243) (L 143146 401 113) (L 145165 509 23) (L 145134 394 325)
   (Cat (Field 1 (Tap 143943 1 None 404 23)) (Cat (Cat (Cat (Cat (Cat (Field 1 (Tap 143914 1 None 404 22)) (Field 1 (Tap 143889 1 None 401 145))) (Cat (Field 1 (Tap 143870 1 None 401 144)) (Field 1 (Tap 143861 1 None 404 17)))) (Cat (Cat (Field 1 (Tap 143834 1 None 401 142)) (Field 1 (Tap 143812 1 None 401 141))) (Cat (Field 1 (Tap 143787 1 None 401 140)) (Zero 7)))) (Cat (Cat (Cat (Field 1 (Tap 143614 1 None 401 137)) (Field 1 (Tap 143575 1 None 401 136))) (Cat (Field 1 (Tap 143547 1 None 419 162)) (Field 1 (Tap 143504 1 None 407 116)))) (Cat (Cat (Field 1 (Tap 143492 1 None 407 114)) (Field 1 (Tap 143480 1 None 407 113))) (Cat (Field 1 (Tap 143477 1 None 407 112)) (Field 1 (Tap 143468 1 None 407 111)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 143457 1 None 407 110)) (Field 1 (Tap 143446 1 None 407 106))) (Cat (Field 1 (Tap 143422 1 None 403 562)) (Field 1 (Tap 143405 1 None 401 135)))) (Cat (Cat (Field 1 (Tap 143390 1 None 401 134)) (Field 1 (Tap 143374 1 None 404 10))) (Cat (Field 1 (Tap 143357 1 None 404 9)) (Field 1 (Tap 143354 1 None 401 138))))) (Cat (Cat (Cat (Field 1 (Tap 143342 1 None 394 301)) (Field 1 (Tap 143332 1 None 394 300))) (Cat (Field 1 (Tap 143318 1 None 394 299)) (Field 1 (Tap 143316 1 None 394 298)))) (Cat (Cat (Field 1 (Tap 143309 1 None 394 297)) (Field 1 (Tap 143307 1 None 394 296))) (Cat (Field 1 (Tap 143297 1 None 394 295)) (Field 1 (Tap 143295 1 None 394 294))))))));
  Pins (L 145427 394 326) (L 145725 401 154) (L 145689 394 348) (L 145964 407 130) (L 145955 404 24) (L 145731 404 27) (L 145726 401 155) (L 146106 419 165) (L 146097 417 276) (L 146514 424 101) (L 146515 427 790) (L 147384 506 267) (L 145703 401 153) (L 147722 509 32) (L 147660 394 387)
   (Cat (Field 1 (Tap 146504 1 None 404 57)) (Cat (Cat (Cat (Cat (Cat (Field 1 (Tap 146462 1 None 404 56)) (Field 1 (Tap 146437 1 None 401 185))) (Cat (Field 1 (Tap 146408 1 None 401 184)) (Field 1 (Tap 146384 1 None 404 51)))) (Cat (Cat (Field 1 (Tap 146353 1 None 401 182)) (Field 1 (Tap 146332 1 None 401 181))) (Cat (Field 1 (Tap 146324 1 None 401 180)) (Zero 7)))) (Cat (Cat (Cat (Field 1 (Tap 146141 1 None 401 177)) (Field 1 (Tap 146129 1 None 401 176))) (Cat (Field 1 (Tap 146106 1 None 419 165)) (Field 1 (Tap 146055 1 None 407 140)))) (Cat (Cat (Field 1 (Tap 146035 1 None 407 138)) (Field 1 (Tap 146016 1 None 407 137))) (Cat (Field 1 (Tap 146002 1 None 407 136)) (Field 1 (Tap 145987 1 None 407 135)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 145974 1 None 407 134)) (Field 1 (Tap 145964 1 None 407 130))) (Cat (Field 1 (Tap 145947 1 None 404 26)) (Field 1 (Tap 145945 1 None 401 175)))) (Cat (Cat (Field 1 (Tap 145921 1 None 401 174)) (Field 1 (Tap 145907 1 None 404 44))) (Cat (Field 1 (Tap 145875 1 None 404 43)) (Field 1 (Tap 145837 1 None 401 178))))) (Cat (Cat (Cat (Field 1 (Tap 145824 1 None 394 363)) (Field 1 (Tap 145815 1 None 394 362))) (Cat (Field 1 (Tap 145807 1 None 394 361)) (Field 1 (Tap 145802 1 None 394 360)))) (Cat (Cat (Field 1 (Tap 145801 1 None 394 359)) (Field 1 (Tap 145800 1 None 394 358))) (Cat (Field 1 (Tap 145797 1 None 394 357)) (Field 1 (Tap 145792 1 None 394 356))))))));
  Pins (L 147958 394 388) (L 148213 401 194) (L 148197 394 410) (L 148515 407 154) (L 148508 404 58) (L 148229 404 61) (L 148228 401 195) (L 148606 419 168) (L 148602 417 279) (L 149004 424 106) (L 149011 427 793) (L 149885 507 19) (L 148203 401 193) (L 150241 509 41) (L 150224 394 449)
   (Cat (Field 1 (Tap 148991 1 None 404 91)) (Cat (Cat (Cat (Cat (Cat (Field 1 (Tap 148979 1 None 404 90)) (Field 1 (Tap 148965 1 None 401 225))) (Cat (Field 1 (Tap 148954 1 None 401 224)) (Field 1 (Tap 148943 1 None 404 85)))) (Cat (Cat (Field 1 (Tap 148902 1 None 401 222)) (Field 1 (Tap 148888 1 None 401 221))) (Cat (Field 1 (Tap 148867 1 None 401 220)) (Zero 7)))) (Cat (Cat (Cat (Field 1 (Tap 148639 1 None 401 217)) (Field 1 (Tap 148622 1 None 401 216))) (Cat (Field 1 (Tap 148606 1 None 419 168)) (Field 1 (Tap 148581 1 None 407 164)))) (Cat (Cat (Field 1 (Tap 148574 1 None 407 162)) (Field 1 (Tap 148570 1 None 407 161))) (Cat (Field 1 (Tap 148563 1 None 407 160)) (Field 1 (Tap 148546 1 None 407 159)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 148531 1 None 407 158)) (Field 1 (Tap 148515 1 None 407 154))) (Cat (Field 1 (Tap 148507 1 None 404 60)) (Field 1 (Tap 148490 1 None 401 215)))) (Cat (Cat (Field 1 (Tap 148451 1 None 401 214)) (Field 1 (Tap 148425 1 None 404 78))) (Cat (Field 1 (Tap 148395 1 None 404 77)) (Field 1 (Tap 148370 1 None 401 218))))) (Cat (Cat (Cat (Field 1 (Tap 148356 1 None 394 425)) (Field 1 (Tap 148350 1 None 394 424))) (Cat (Field 1 (Tap 148338 1 None 394 423)) (Field 1 (Tap 148323 1 None 394 422)))) (Cat (Cat (Field 1 (Tap 148305 1 None 394 421)) (Field 1 (Tap 148293 1 None 394 420))) (Cat (Field 1 (Tap 148284 1 None 394 419)) (Field 1 (Tap 148278 1 None 394 418))))))));
  Pins (L 150478 394 450) (L 150699 401 234) (L 150688 394 472) (L 151036 407 178) (L 151034 404 92) (L 150712 404 95) (L 150708 401 235) (L 151091 419 171) (L 151090 417 282) (L 151489 424 111) (L 151494 427 796) (L 152366 507 43) (L 150689 401 233) (L 152744 509 50) (L 152710 394 511)
   (Cat (Field 1 (Tap 151480 1 None 404 125)) (Cat (Cat (Cat (Cat (Cat (Field 1 (Tap 151474 1 None 404 124)) (Field 1 (Tap 151462 1 None 401 265))) (Cat (Field 1 (Tap 151453 1 None 401 264)) (Field 1 (Tap 151431 1 None 404 119)))) (Cat (Cat (Field 1 (Tap 151419 1 None 401 262)) (Field 1 (Tap 151408 1 None 401 261))) (Cat (Field 1 (Tap 151404 1 None 401 260)) (Zero 7)))) (Cat (Cat (Cat (Field 1 (Tap 151123 1 None 401 257)) (Field 1 (Tap 151104 1 None 401 256))) (Cat (Field 1 (Tap 151091 1 None 419 171)) (Field 1 (Tap 151080 1 None 407 188)))) (Cat (Cat (Field 1 (Tap 151070 1 None 407 186)) (Field 1 (Tap 151063 1 None 407 185))) (Cat (Field 1 (Tap 151046 1 None 407 184)) (Field 1 (Tap 151045 1 None 407 183)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 151038 1 None 407 182)) (Field 1 (Tap 151036 1 None 407 178))) (Cat (Field 1 (Tap 151024 1 None 404 94)) (Field 1 (Tap 151023 1 None 401 255)))) (Cat (Cat (Field 1 (Tap 151011 1 None 401 254)) (Field 1 (Tap 150983 1 None 404 112))) (Cat (Field 1 (Tap 150950 1 None 404 111)) (Field 1 (Tap 150907 1 None 401 258))))) (Cat (Cat (Cat (Field 1 (Tap 150877 1 None 394 487)) (Field 1 (Tap 150864 1 None 394 486))) (Cat (Field 1 (Tap 150856 1 None 394 485)) (Field 1 (Tap 150841 1 None 394 484)))) (Cat (Cat (Field 1 (Tap 150835 1 None 394 483)) (Field 1 (Tap 150827 1 None 394 482))) (Cat (Field 1 (Tap 150815 1 None 394 481)) (Field 1 (Tap 150810 1 None 394 480))))))))].
Definition pin i:=nth i links (hd (Pins (L 1 0 0) (L 1 0 0) (L 1 0 0) (L 1 0 0) (L 1 0 0) (L 1 0 0) (L 1 0 0) (L 1 0 0) (L 1 0 0) (L 1 0 0) (L 1 0 0) (L 1 0 0) (L 1 0 0) (L 1 0 0) (L 1 0 0) (Zero 1)) links).
Definition candidates p:=[id (a p);id (b p);id (invalid p)].
Definition pair l x y:=drives l 1 (VExprBinOp VBinBAnd (op x) (op y)).
Definition wires i :=
 let x:=StqFastTypePins.port i in let q:=queue x in let v:=bits x in let p:=pin i in
 let r:=port i in
 GprLastImmVector.check (candidates p) v=true /\
 q=GprPermitTree.queue (GprPermitPins.port i) /\
 drives (csr p) 1 (test q 115) /\
 pair (s1 p) (csr p) (t1 p) /\ atwidth (t1 p) 1 /\
 pair (a p) (s1 p) (e p) /\ atwidth (e p) 1 /\
 pair (s2 p) (csr p) (t2 p) /\ atwidth (t2 p) 1 /\
 pair (b p) (s2 p) (h p) /\ atwidth (h p) 1 /\
 drives (any p) 1 (VExprUniOp VUniOr (expr (all p))) /\ well (all p) /\
 seek (all p) 8 1=Some (id (alu r),0) /\ seek (all p) 9 1=Some (id (mul r),0) /\
 seek (all p) 10 1=Some (id (divsel r),0) /\ width_of_tree (all p)=39 /\
 drives (invalid p) 1 (VExprUniOp VUniNot (op (any p))) /\
 drives (muxed p) 1 (VExprCond (op (csr p)) (op (csr_imm p)) (tap_expr 1 (t (root v) 22 12))) /\
 atwidth (csr_imm p) 1 /\ pair (out p) (muxed p) (accept p) /\ atwidth (accept p) 1.
Import GprPermitFast.
Definition pages:list nat:=[394;400;401;403;404;407;417;419;424;427;506;507;508;509]%nat.
Fixpoint well_b f tr := match tr with
 | Field w t => (w=?1) && proper_b f t
 | Zero w => 0 <? w
 | Cat l r => well_b f l && well_b f r && (width_of_tree r <? 2^32)
 end.
Lemma well_ok tr : well_b (WbRobMask.cache pages) tr=true -> well tr.
Proof.
 induction tr;cbn [well_b well].
 - rewrite andb_true_iff,Z.eqb_eq. intros [-> D]. split;[lia|].
   apply proper_ok in D. unfold GprPermitTree.proper1,WbRobMask.shape in D. rewrite WbRobMask.cache_ok in D. exact D.
 - apply Z.ltb_lt.
 - rewrite !andb_true_iff,Z.ltb_lt. intuition.
Qed.
Definition band_b f l x y:=drives_b f l 1 (VExprBinOp VBinBAnd (op x) (op y)).
Definition verify f i :=
 let x:=StqFastTypePins.port i in let q:=queue x in let v:=bits x in let p:=pin i in
 drives_b f (csr p) 1 (test q 115) &&
 band_b f (s1 p) (csr p) (t1 p) && shape_b f (t1 p) 1 &&
 band_b f (a p) (s1 p) (e p) && shape_b f (e p) 1 &&
 band_b f (s2 p) (csr p) (t2 p) && shape_b f (t2 p) 1 &&
 band_b f (b p) (s2 p) (h p) && shape_b f (h p) 1 &&
 well_b f (all p) &&
 shape_b f (csr_imm p) 1 && band_b f (out p) (muxed p) (accept p) && shape_b f (accept p) 1.
Lemma cert: forallb (verify (WbRobMask.cache pages)) (seq 0 8)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma verified i : (i<8)%nat -> wires i.
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) cert i (proj2 (in_seq 8 0 i) ltac:(lia))) as V.
 unfold verify,band_b in V. cbv zeta in V. rewrite !andb_true_iff in V.
 unfold wires,pair. cbv zeta.
 assert (S:let x:=StqFastTypePins.port i in let p:=pin i in let r:=port i in
 GprLastImmVector.check (candidates p) (bits x)=true /\
 queue x=GprPermitTree.queue (GprPermitPins.port i) /\
 seek (all p) 8 1=Some (id (alu r),0) /\ seek (all p) 9 1=Some (id (mul r),0) /\
 seek (all p) 10 1=Some (id (divsel r),0) /\ width_of_tree (all p)=39 /\
 drives (any p) 1 (VExprUniOp VUniOr (expr (all p))) /\
 drives (invalid p) 1 (VExprUniOp VUniNot (op (any p))) /\
 drives (muxed p) 1 (VExprCond (op (csr p)) (op (csr_imm p)) (tap_expr 1 (t (root (bits x)) 22 12)))).
 { do 8 (destruct i;[vm_compute;repeat split;reflexivity|]);lia. }
 cbv zeta in S. destruct S as (A & B & C & D & E & G).
 repeat match goal with H:_ /\ _ |- _ => destruct H end.
 repeat apply conj;first [assumption|apply (GprPositiveMask.extract pages);assumption|
   apply (GprPositiveMask.width pages);assumption|apply well_ok;assumption].
Qed.
End GprLastImmPins.
