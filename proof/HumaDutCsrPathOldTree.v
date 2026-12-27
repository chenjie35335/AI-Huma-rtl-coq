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
From Huma Require Import HumaDutStateNextFresh HumaDutStateNextInput HumaDutRobMask HumaDutExMulMask.
From Huma Require Import HumaDutStateNextGrant HumaDutWbRobMask.
From Huma Require Import HumaDutStateNextMuxTree HumaDutStateNextOnehot HumaDutStateNextMerge
 HumaDutStateNextMap HumaDutTrapLogic HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutResultCheck HumaDutResult HumaDutMoveTree HumaDutCsrPathOldLaunch.
Module CsrPathOldTree.
Import StateNextMuxTree StateNextMap MoveTree.
Definition addr i:=L (256304+29*Z.of_nat i) 863 (222+29*i).
Definition sel i k:=match k with O=>not5 (op (addr i)) | S _=>
 VExprBinOp VBinEq (op (addr i)) (RV.lit 6 (Z.of_nat k)) end.
Fixpoint wired f i tr:=match tr with
| Leaf o s k => (k<33)%nat /\ WbRobMask.shape f (slot k) 7 /\
 WbRobMask.eqn_at f s 1 (sel i k) /\
 WbRobMask.eqn_at f o 7 (land (op (slot k)) (spread (op s)))
| Join o x y=>WbRobMask.eqn_at f o 7 (VExprBinOp VBinBOr (op (root x)) (op (root y))) /\
 wired f i x /\ wired f i y end.
Definition trees:=[
(Join (L 203255 268 349) (Join (L 203253 267 974) (Join (L 203251 267 556) (Join (L 203249 254 94) (Join (L 203247 250 1006) (Join (L 203245 250 55) (Join (L 203243 247 80) (Join (L 203241 222 191) (Join (L 203239 218 208) (Join (L 203237 198 341) (Join (L 203235 197 267) (Join (L 203233 196 371) (Join (L 203231 195 2) (Join (L 203229 193 7) (Join (L 203227 190 517) (Join (L 203225 168 204) (Join (L 203223 163 183) (Join (L 203221 162 55) (Join (L 203219 161 55) (Join (L 203217 160 30) (Join (L 203215 156 947) (Join (L 203213 134 51) (Join (L 203211 132 741) (Join (L 203209 130 477) (Join (L 203207 129 43) (Join (L 203205 123 589) (Join (L 203203 120 264) (Join (L 203201 117 565) (Join (L 203199 113 110) (Join (L 203197 107 154) (Join (L 203195 102 750) (Join (L 203193 67 431) (Leaf (L 203191 17 241) (L 203157 2 228) 0)
    (Leaf (L 203192 17 242) (L 203158 2 229) 1))
    (Leaf (L 203194 17 243) (L 203159 2 230) 2))
    (Leaf (L 203196 17 244) (L 203160 2 231) 3))
    (Leaf (L 203198 17 245) (L 203161 2 232) 4))
    (Leaf (L 203200 17 246) (L 203162 2 233) 5))
    (Leaf (L 203202 17 247) (L 203163 2 234) 6))
    (Leaf (L 203204 17 248) (L 203164 2 235) 7))
    (Leaf (L 203206 17 249) (L 203165 2 236) 8))
    (Leaf (L 203208 17 250) (L 203166 2 237) 9))
    (Leaf (L 203210 17 251) (L 203167 2 238) 10))
    (Leaf (L 203212 17 252) (L 203168 2 239) 11))
    (Leaf (L 203214 17 253) (L 203169 2 240) 12))
    (Leaf (L 203216 17 254) (L 203170 2 241) 13))
    (Leaf (L 203218 17 255) (L 203171 2 242) 14))
    (Leaf (L 203220 17 256) (L 203172 2 243) 15))
    (Leaf (L 203222 17 257) (L 203173 2 244) 16))
    (Leaf (L 203224 17 258) (L 203174 2 245) 17))
    (Leaf (L 203226 17 259) (L 203175 2 246) 18))
    (Leaf (L 203228 17 260) (L 203176 2 247) 19))
    (Leaf (L 203230 17 261) (L 203178 2 248) 20))
    (Leaf (L 203232 17 262) (L 203179 2 249) 21))
    (Leaf (L 203234 17 263) (L 203180 2 250) 22))
    (Leaf (L 203236 17 264) (L 203181 2 251) 23))
    (Leaf (L 203238 17 265) (L 203182 2 252) 24))
    (Leaf (L 203240 17 266) (L 203183 2 253) 25))
    (Leaf (L 203242 17 267) (L 203184 2 254) 26))
    (Leaf (L 203244 17 268) (L 203185 2 255) 27))
    (Leaf (L 203246 17 269) (L 203186 2 256) 28))
    (Leaf (L 203248 17 270) (L 203187 2 257) 29))
    (Leaf (L 203250 17 271) (L 203188 2 258) 30))
    (Leaf (L 203252 17 272) (L 203189 2 259) 31))
    (Leaf (L 203254 17 273) (L 203190 2 260) 32));
(Join (L 203354 268 351) (Join (L 203352 267 976) (Join (L 203350 267 558) (Join (L 203348 254 96) (Join (L 203346 250 1008) (Join (L 203344 250 57) (Join (L 203341 247 82) (Join (L 203339 222 193) (Join (L 203337 218 210) (Join (L 203335 198 343) (Join (L 203333 197 269) (Join (L 203331 196 373) (Join (L 203329 195 4) (Join (L 203327 193 9) (Join (L 203325 190 519) (Join (L 203323 168 206) (Join (L 203321 163 185) (Join (L 203319 162 57) (Join (L 203317 161 106) (Join (L 203315 160 60) (Join (L 203313 156 987) (Join (L 203311 134 231) (Join (L 203309 132 797) (Join (L 203307 130 533) (Join (L 203305 129 99) (Join (L 203303 123 645) (Join (L 203301 120 338) (Join (L 203299 117 617) (Join (L 203297 114 0) (Join (L 203295 107 233) (Join (L 203293 102 789) (Join (L 203291 67 451) (Leaf (L 203289 17 349) (L 203256 2 438) 0)
    (Leaf (L 203290 17 350) (L 203257 2 439) 1))
    (Leaf (L 203292 17 351) (L 203258 2 440) 2))
    (Leaf (L 203294 17 352) (L 203259 2 441) 3))
    (Leaf (L 203296 17 353) (L 203260 2 442) 4))
    (Leaf (L 203298 17 354) (L 203261 2 443) 5))
    (Leaf (L 203300 17 355) (L 203262 2 444) 6))
    (Leaf (L 203302 17 356) (L 203263 2 445) 7))
    (Leaf (L 203304 17 357) (L 203264 2 446) 8))
    (Leaf (L 203306 17 358) (L 203265 2 447) 9))
    (Leaf (L 203308 17 359) (L 203266 2 448) 10))
    (Leaf (L 203310 17 360) (L 203267 2 449) 11))
    (Leaf (L 203312 17 361) (L 203268 2 450) 12))
    (Leaf (L 203314 17 362) (L 203269 2 451) 13))
    (Leaf (L 203316 17 363) (L 203270 2 452) 14))
    (Leaf (L 203318 17 364) (L 203271 2 453) 15))
    (Leaf (L 203320 17 365) (L 203272 2 454) 16))
    (Leaf (L 203322 17 366) (L 203273 2 455) 17))
    (Leaf (L 203324 17 367) (L 203274 2 456) 18))
    (Leaf (L 203326 17 368) (L 203275 2 457) 19))
    (Leaf (L 203328 17 369) (L 203276 2 458) 20))
    (Leaf (L 203330 17 370) (L 203277 2 459) 21))
    (Leaf (L 203332 17 371) (L 203278 2 460) 22))
    (Leaf (L 203334 17 372) (L 203279 2 461) 23))
    (Leaf (L 203336 17 373) (L 203280 2 462) 24))
    (Leaf (L 203338 17 374) (L 203281 2 463) 25))
    (Leaf (L 203340 17 375) (L 203282 2 464) 26))
    (Leaf (L 203342 17 376) (L 203283 2 465) 27))
    (Leaf (L 203345 17 377) (L 203284 2 466) 28))
    (Leaf (L 203347 17 378) (L 203285 2 467) 29))
    (Leaf (L 203349 17 379) (L 203286 2 468) 30))
    (Leaf (L 203351 17 380) (L 203287 2 469) 31))
    (Leaf (L 203353 17 381) (L 203288 2 470) 32));
(Join (L 203459 268 353) (Join (L 203457 267 978) (Join (L 203455 267 560) (Join (L 203453 254 98) (Join (L 203450 250 1010) (Join (L 203448 250 59) (Join (L 203446 247 84) (Join (L 203444 222 195) (Join (L 203442 218 212) (Join (L 203440 198 345) (Join (L 203438 197 271) (Join (L 203436 196 375) (Join (L 203434 195 6) (Join (L 203432 193 11) (Join (L 203429 190 521) (Join (L 203427 168 208) (Join (L 203425 163 187) (Join (L 203423 162 59) (Join (L 203421 161 108) (Join (L 203419 160 62) (Join (L 203417 156 989) (Join (L 203415 134 236) (Join (L 203413 132 804) (Join (L 203411 130 543) (Join (L 203408 129 112) (Join (L 203406 123 661) (Join (L 203404 120 372) (Join (L 203402 117 642) (Join (L 203400 114 27) (Join (L 203398 107 267) (Join (L 203396 103 27) (Join (L 203394 67 471) (Leaf (L 203392 18 39) (L 203355 2 654) 0)
    (Leaf (L 203393 18 40) (L 203356 2 655) 1))
    (Leaf (L 203395 18 41) (L 203357 2 656) 2))
    (Leaf (L 203397 18 42) (L 203359 2 657) 3))
    (Leaf (L 203399 18 43) (L 203360 2 658) 4))
    (Leaf (L 203401 18 44) (L 203361 2 659) 5))
    (Leaf (L 203403 18 45) (L 203362 2 660) 6))
    (Leaf (L 203405 18 46) (L 203363 2 661) 7))
    (Leaf (L 203407 18 47) (L 203364 2 662) 8))
    (Leaf (L 203410 18 48) (L 203365 2 663) 9))
    (Leaf (L 203412 18 49) (L 203366 2 664) 10))
    (Leaf (L 203414 18 50) (L 203367 2 665) 11))
    (Leaf (L 203416 18 51) (L 203368 2 666) 12))
    (Leaf (L 203418 18 52) (L 203370 2 667) 13))
    (Leaf (L 203420 18 53) (L 203371 2 668) 14))
    (Leaf (L 203422 18 54) (L 203372 2 669) 15))
    (Leaf (L 203424 18 55) (L 203373 2 670) 16))
    (Leaf (L 203426 18 56) (L 203374 2 671) 17))
    (Leaf (L 203428 18 57) (L 203375 2 672) 18))
    (Leaf (L 203431 18 58) (L 203376 2 673) 19))
    (Leaf (L 203433 18 59) (L 203377 2 674) 20))
    (Leaf (L 203435 18 60) (L 203378 2 675) 21))
    (Leaf (L 203437 18 61) (L 203379 2 676) 22))
    (Leaf (L 203439 18 62) (L 203381 2 677) 23))
    (Leaf (L 203441 18 63) (L 203382 2 678) 24))
    (Leaf (L 203443 18 64) (L 203383 2 679) 25))
    (Leaf (L 203445 18 65) (L 203384 2 680) 26))
    (Leaf (L 203447 18 66) (L 203385 2 681) 27))
    (Leaf (L 203449 18 67) (L 203386 2 682) 28))
    (Leaf (L 203452 18 68) (L 203387 2 683) 29))
    (Leaf (L 203454 18 69) (L 203388 2 684) 30))
    (Leaf (L 203456 18 70) (L 203389 2 685) 31))
    (Leaf (L 203458 18 71) (L 203390 2 686) 32));
(Join (L 203564 268 355) (Join (L 203562 267 980) (Join (L 203560 267 562) (Join (L 203557 254 100) (Join (L 203555 250 1012) (Join (L 203553 250 61) (Join (L 203551 247 86) (Join (L 203549 222 197) (Join (L 203547 218 214) (Join (L 203545 198 347) (Join (L 203543 197 273) (Join (L 203541 196 377) (Join (L 203539 195 8) (Join (L 203536 193 13) (Join (L 203534 190 523) (Join (L 203532 168 210) (Join (L 203530 163 189) (Join (L 203528 162 61) (Join (L 203526 161 110) (Join (L 203524 160 64) (Join (L 203522 156 991) (Join (L 203520 134 238) (Join (L 203518 132 811) (Join (L 203515 130 550) (Join (L 203513 129 119) (Join (L 203511 123 668) (Join (L 203509 120 391) (Join (L 203507 117 652) (Join (L 203505 114 36) (Join (L 203503 107 298) (Join (L 203501 103 60) (Join (L 203499 67 491) (Leaf (L 203496 18 147) (L 203460 2 876) 0)
    (Leaf (L 203498 18 148) (L 203461 2 877) 1))
    (Leaf (L 203500 18 149) (L 203462 2 878) 2))
    (Leaf (L 203502 18 150) (L 203463 2 879) 3))
    (Leaf (L 203504 18 151) (L 203465 2 880) 4))
    (Leaf (L 203506 18 152) (L 203466 2 881) 5))
    (Leaf (L 203508 18 153) (L 203467 2 882) 6))
    (Leaf (L 203510 18 154) (L 203468 2 883) 7))
    (Leaf (L 203512 18 155) (L 203469 2 884) 8))
    (Leaf (L 203514 18 156) (L 203470 2 885) 9))
    (Leaf (L 203516 18 157) (L 203471 2 886) 10))
    (Leaf (L 203519 18 158) (L 203472 2 887) 11))
    (Leaf (L 203521 18 159) (L 203473 2 888) 12))
    (Leaf (L 203523 18 160) (L 203474 2 889) 13))
    (Leaf (L 203525 18 161) (L 203476 2 890) 14))
    (Leaf (L 203527 18 162) (L 203477 2 891) 15))
    (Leaf (L 203529 18 163) (L 203478 2 892) 16))
    (Leaf (L 203531 18 164) (L 203479 2 893) 17))
    (Leaf (L 203533 18 165) (L 203480 2 894) 18))
    (Leaf (L 203535 18 166) (L 203481 2 895) 19))
    (Leaf (L 203537 18 167) (L 203482 2 896) 20))
    (Leaf (L 203540 18 168) (L 203483 2 897) 21))
    (Leaf (L 203542 18 169) (L 203484 2 898) 22))
    (Leaf (L 203544 18 170) (L 203485 2 899) 23))
    (Leaf (L 203546 18 171) (L 203487 2 900) 24))
    (Leaf (L 203548 18 172) (L 203488 2 901) 25))
    (Leaf (L 203550 18 173) (L 203489 2 902) 26))
    (Leaf (L 203552 18 174) (L 203490 2 903) 27))
    (Leaf (L 203554 18 175) (L 203491 2 904) 28))
    (Leaf (L 203556 18 176) (L 203492 2 905) 29))
    (Leaf (L 203558 18 177) (L 203493 2 906) 30))
    (Leaf (L 203561 18 178) (L 203494 2 907) 31))
    (Leaf (L 203563 18 179) (L 203495 2 908) 32));
(Join (L 203667 268 357) (Join (L 203665 267 982) (Join (L 203663 267 564) (Join (L 203661 254 102) (Join (L 203659 250 1014) (Join (L 203657 250 63) (Join (L 203654 247 88) (Join (L 203652 222 199) (Join (L 203650 218 216) (Join (L 203648 198 349) (Join (L 203646 197 275) (Join (L 203644 196 379) (Join (L 203642 195 10) (Join (L 203640 193 15) (Join (L 203638 190 525) (Join (L 203636 168 212) (Join (L 203634 163 191) (Join (L 203632 162 63) (Join (L 203630 161 112) (Join (L 203628 160 66) (Join (L 203626 156 993) (Join (L 203624 134 240) (Join (L 203622 132 815) (Join (L 203620 130 557) (Join (L 203618 129 126) (Join (L 203616 123 675) (Join (L 203614 120 407) (Join (L 203612 117 662) (Join (L 203610 114 45) (Join (L 203608 107 326) (Join (L 203606 103 90) (Join (L 203603 67 511) (Leaf (L 203601 19 48) (L 203565 2 1104) 0)
    (Leaf (L 203602 19 49) (L 203566 2 1105) 1))
    (Leaf (L 203605 19 50) (L 203567 2 1106) 2))
    (Leaf (L 203607 19 51) (L 203568 2 1107) 3))
    (Leaf (L 203609 19 52) (L 203569 2 1108) 4))
    (Leaf (L 203611 19 53) (L 203570 2 1109) 5))
    (Leaf (L 203613 19 54) (L 203572 2 1110) 6))
    (Leaf (L 203615 19 55) (L 203573 2 1111) 7))
    (Leaf (L 203617 19 56) (L 203574 2 1112) 8))
    (Leaf (L 203619 19 57) (L 203575 2 1113) 9))
    (Leaf (L 203621 19 58) (L 203576 2 1114) 10))
    (Leaf (L 203623 19 59) (L 203577 2 1115) 11))
    (Leaf (L 203625 19 60) (L 203578 2 1116) 12))
    (Leaf (L 203627 19 61) (L 203579 2 1117) 13))
    (Leaf (L 203629 19 62) (L 203580 2 1118) 14))
    (Leaf (L 203631 19 63) (L 203581 2 1119) 15))
    (Leaf (L 203633 19 64) (L 203583 2 1120) 16))
    (Leaf (L 203635 19 65) (L 203584 2 1121) 17))
    (Leaf (L 203637 19 66) (L 203585 2 1122) 18))
    (Leaf (L 203639 19 67) (L 203586 2 1123) 19))
    (Leaf (L 203641 19 68) (L 203587 2 1124) 20))
    (Leaf (L 203643 19 69) (L 203588 2 1125) 21))
    (Leaf (L 203645 19 70) (L 203589 2 1126) 22))
    (Leaf (L 203647 19 71) (L 203590 2 1127) 23))
    (Leaf (L 203649 19 72) (L 203591 2 1128) 24))
    (Leaf (L 203651 19 73) (L 203592 2 1129) 25))
    (Leaf (L 203653 19 74) (L 203594 2 1130) 26))
    (Leaf (L 203656 19 75) (L 203595 2 1131) 27))
    (Leaf (L 203658 19 76) (L 203596 2 1132) 28))
    (Leaf (L 203660 19 77) (L 203597 2 1133) 29))
    (Leaf (L 203662 19 78) (L 203598 2 1134) 30))
    (Leaf (L 203664 19 79) (L 203599 2 1135) 31))
    (Leaf (L 203666 19 80) (L 203600 2 1136) 32));
(Join (L 203769 268 359) (Join (L 203767 267 984) (Join (L 203765 267 566) (Join (L 203763 254 104) (Join (L 203761 250 1016) (Join (L 203759 250 65) (Join (L 203757 247 90) (Join (L 203755 222 201) (Join (L 203753 218 218) (Join (L 203751 198 351) (Join (L 203749 197 277) (Join (L 203747 196 381) (Join (L 203745 195 12) (Join (L 203743 193 17) (Join (L 203741 190 527) (Join (L 203739 168 214) (Join (L 203737 163 193) (Join (L 203735 162 65) (Join (L 203733 161 114) (Join (L 203731 160 68) (Join (L 203729 156 995) (Join (L 203727 134 242) (Join (L 203725 132 819) (Join (L 203723 130 561) (Join (L 203721 129 133) (Join (L 203718 123 682) (Join (L 203716 120 420) (Join (L 203714 117 672) (Join (L 203712 114 54) (Join (L 203710 107 351) (Join (L 203708 103 117) (Join (L 203706 67 531) (Leaf (L 203704 19 156) (L 203668 2 1338) 0)
    (Leaf (L 203705 19 157) (L 203669 2 1339) 1))
    (Leaf (L 203707 19 158) (L 203671 2 1340) 2))
    (Leaf (L 203709 19 159) (L 203672 2 1341) 3))
    (Leaf (L 203711 19 160) (L 203673 2 1342) 4))
    (Leaf (L 203713 19 161) (L 203674 2 1343) 5))
    (Leaf (L 203715 19 162) (L 203675 2 1344) 6))
    (Leaf (L 203717 19 163) (L 203676 2 1345) 7))
    (Leaf (L 203719 19 164) (L 203677 2 1346) 8))
    (Leaf (L 203722 19 165) (L 203678 2 1347) 9))
    (Leaf (L 203724 19 166) (L 203679 2 1348) 10))
    (Leaf (L 203726 19 167) (L 203680 2 1349) 11))
    (Leaf (L 203728 19 168) (L 203682 2 1350) 12))
    (Leaf (L 203730 19 169) (L 203683 2 1351) 13))
    (Leaf (L 203732 19 170) (L 203684 2 1352) 14))
    (Leaf (L 203734 19 171) (L 203685 2 1353) 15))
    (Leaf (L 203736 19 172) (L 203686 2 1354) 16))
    (Leaf (L 203738 19 173) (L 203688 2 1355) 17))
    (Leaf (L 203740 19 174) (L 203689 2 1356) 18))
    (Leaf (L 203742 19 175) (L 203690 2 1357) 19))
    (Leaf (L 203744 19 176) (L 203691 2 1358) 20))
    (Leaf (L 203746 19 177) (L 203692 2 1359) 21))
    (Leaf (L 203748 19 178) (L 203693 2 1360) 22))
    (Leaf (L 203750 19 179) (L 203694 2 1361) 23))
    (Leaf (L 203752 19 180) (L 203695 2 1362) 24))
    (Leaf (L 203754 19 181) (L 203696 2 1363) 25))
    (Leaf (L 203756 19 182) (L 203697 2 1364) 26))
    (Leaf (L 203758 19 183) (L 203698 2 1365) 27))
    (Leaf (L 203760 19 184) (L 203699 2 1366) 28))
    (Leaf (L 203762 19 185) (L 203700 2 1367) 29))
    (Leaf (L 203764 19 186) (L 203701 2 1368) 30))
    (Leaf (L 203766 19 187) (L 203702 2 1369) 31))
    (Leaf (L 203768 19 188) (L 203703 2 1370) 32));
(Join (L 203874 268 361) (Join (L 203872 268 1) (Join (L 203870 267 568) (Join (L 203868 254 106) (Join (L 203866 250 1018) (Join (L 203864 250 67) (Join (L 203862 247 92) (Join (L 203860 222 203) (Join (L 203856 218 220) (Join (L 203854 198 353) (Join (L 203852 197 279) (Join (L 203850 196 383) (Join (L 203848 195 14) (Join (L 203845 193 19) (Join (L 203843 190 529) (Join (L 203841 168 216) (Join (L 203839 163 195) (Join (L 203837 162 67) (Join (L 203834 161 116) (Join (L 203832 160 70) (Join (L 203830 156 997) (Join (L 203828 134 244) (Join (L 203826 132 823) (Join (L 203823 130 565) (Join (L 203821 129 137) (Join (L 203819 123 689) (Join (L 203817 120 430) (Join (L 203815 117 682) (Join (L 203812 114 63) (Join (L 203810 107 373) (Join (L 203808 103 141) (Join (L 203806 67 551) (Leaf (L 203804 20 63) (L 203770 3 178) 0)
    (Leaf (L 203805 20 64) (L 203771 3 179) 1))
    (Leaf (L 203807 20 65) (L 203772 3 180) 2))
    (Leaf (L 203809 20 66) (L 203773 3 181) 3))
    (Leaf (L 203811 20 67) (L 203774 3 182) 4))
    (Leaf (L 203814 20 68) (L 203775 3 183) 5))
    (Leaf (L 203816 20 69) (L 203776 3 184) 6))
    (Leaf (L 203818 20 70) (L 203777 3 185) 7))
    (Leaf (L 203820 20 71) (L 203778 3 186) 8))
    (Leaf (L 203822 20 72) (L 203780 3 187) 9))
    (Leaf (L 203825 20 73) (L 203781 3 188) 10))
    (Leaf (L 203827 20 74) (L 203782 3 189) 11))
    (Leaf (L 203829 20 75) (L 203783 3 190) 12))
    (Leaf (L 203831 20 76) (L 203784 3 191) 13))
    (Leaf (L 203833 20 77) (L 203785 3 192) 14))
    (Leaf (L 203836 20 78) (L 203786 3 193) 15))
    (Leaf (L 203838 20 79) (L 203787 3 194) 16))
    (Leaf (L 203840 20 80) (L 203788 3 195) 17))
    (Leaf (L 203842 20 81) (L 203789 3 196) 18))
    (Leaf (L 203844 20 82) (L 203790 3 197) 19))
    (Leaf (L 203847 20 83) (L 203791 3 198) 20))
    (Leaf (L 203849 20 84) (L 203792 3 199) 21))
    (Leaf (L 203851 20 85) (L 203793 3 200) 22))
    (Leaf (L 203853 20 86) (L 203794 3 201) 23))
    (Leaf (L 203855 20 87) (L 203795 3 202) 24))
    (Leaf (L 203859 20 88) (L 203796 3 203) 25))
    (Leaf (L 203861 20 89) (L 203797 3 204) 26))
    (Leaf (L 203863 20 90) (L 203798 3 205) 27))
    (Leaf (L 203865 20 91) (L 203799 3 206) 28))
    (Leaf (L 203867 20 92) (L 203800 3 207) 29))
    (Leaf (L 203869 20 93) (L 203801 3 208) 30))
    (Leaf (L 203871 20 94) (L 203802 3 209) 31))
    (Leaf (L 203873 20 95) (L 203803 3 210) 32));
(Join (L 203979 268 363) (Join (L 203977 268 3) (Join (L 203975 267 570) (Join (L 203973 254 108) (Join (L 203971 250 1020) (Join (L 203969 250 69) (Join (L 203967 247 94) (Join (L 203965 222 205) (Join (L 203963 218 222) (Join (L 203961 198 355) (Join (L 203959 197 281) (Join (L 203957 196 385) (Join (L 203955 195 16) (Join (L 203953 193 21) (Join (L 203951 190 531) (Join (L 203949 168 218) (Join (L 203947 163 197) (Join (L 203945 162 69) (Join (L 203943 161 118) (Join (L 203941 160 72) (Join (L 203939 156 999) (Join (L 203937 134 246) (Join (L 203935 132 827) (Join (L 203933 130 569) (Join (L 203931 129 141) (Join (L 203929 123 693) (Join (L 203927 120 437) (Join (L 203924 117 692) (Join (L 203922 114 72) (Join (L 203920 107 392) (Join (L 203918 103 162) (Join (L 203916 67 571) (Leaf (L 203914 20 171) (L 203876 3 424) 0)
    (Leaf (L 203915 20 172) (L 203877 3 425) 1))
    (Leaf (L 203917 20 173) (L 203878 3 426) 2))
    (Leaf (L 203919 20 174) (L 203879 3 427) 3))
    (Leaf (L 203921 20 175) (L 203880 3 428) 4))
    (Leaf (L 203923 20 176) (L 203882 3 429) 5))
    (Leaf (L 203925 20 177) (L 203883 3 430) 6))
    (Leaf (L 203928 20 178) (L 203884 3 431) 7))
    (Leaf (L 203930 20 179) (L 203885 3 432) 8))
    (Leaf (L 203932 20 180) (L 203886 3 433) 9))
    (Leaf (L 203934 20 181) (L 203888 3 434) 10))
    (Leaf (L 203936 20 182) (L 203889 3 435) 11))
    (Leaf (L 203938 20 183) (L 203890 3 436) 12))
    (Leaf (L 203940 20 184) (L 203891 3 437) 13))
    (Leaf (L 203942 20 185) (L 203892 3 438) 14))
    (Leaf (L 203944 20 186) (L 203894 3 439) 15))
    (Leaf (L 203946 20 187) (L 203895 3 440) 16))
    (Leaf (L 203948 20 188) (L 203896 3 441) 17))
    (Leaf (L 203950 20 189) (L 203897 3 442) 18))
    (Leaf (L 203952 20 190) (L 203898 3 443) 19))
    (Leaf (L 203954 20 191) (L 203900 3 444) 20))
    (Leaf (L 203956 20 192) (L 203901 3 445) 21))
    (Leaf (L 203958 20 193) (L 203902 3 446) 22))
    (Leaf (L 203960 20 194) (L 203903 3 447) 23))
    (Leaf (L 203962 20 195) (L 203904 3 448) 24))
    (Leaf (L 203964 20 196) (L 203905 3 449) 25))
    (Leaf (L 203966 20 197) (L 203906 3 450) 26))
    (Leaf (L 203968 20 198) (L 203907 3 451) 27))
    (Leaf (L 203970 20 199) (L 203908 3 452) 28))
    (Leaf (L 203972 20 200) (L 203909 3 453) 29))
    (Leaf (L 203974 21 0) (L 203911 3 454) 30))
    (Leaf (L 203976 21 1) (L 203912 3 455) 31))
    (Leaf (L 203978 21 2) (L 203913 3 456) 32))].
Definition path i:=nth i trees (Leaf (L 0 0 0) (L 0 0 0) 0).
Definition cvt l:=Result.P (id l) (ReadZero.page l) (idx l).
Definition check f l:=ResultCheck.drives_b f (cvt l).
Fixpoint test f i tr:=match tr with
| Leaf o s k => Nat.ltb k 33 && check f s 1 (sel i k) &&
 check f o 7 (land (op (slot k)) (spread (op s)))
| Join o x y=> check f o 7 (VExprBinOp VBinBOr (op (root x)) (op (root y))) &&
 test f i x && test f i y end.
Definition mask:=map (fun i=>existsb (Nat.eqb i) MoveTree.pages) (seq 0 269).
Lemma verify:(let f:=ResultCheck.cache mask in forallb (fun i=>test f i (path i)) (seq 0 8))=true.
Proof. vm_compute;reflexivity. Qed.
Local Definition m863:=Eval vm_compute in List.app (List.repeat false 863) [true].
Local Lemma slots : (let f:=ResultCheck.cache m863 in
 forallb (fun k=>ResultCheck.atw_b f (cvt (slot k)) 7) (seq 0 33) &&
 forallb (fun i=>ResultCheck.atw_b f (cvt (addr i)) 6) (seq 0 8))=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma addr_ok i:(i<8)%nat -> atwidth (addr i) 6.
Proof.
 intro I. pose proof slots as H. cbv zeta in H. apply andb_prop in H as [_ B].
 exact (ResultCheck.atw_ok _ _ _ (proj1 (forallb_forall _ _) B i (proj2 (in_seq 8 0 i) ltac:(lia)))).
Qed.
Lemma shape k:(k<33)%nat -> WbRobMask.shape (row_at cells) (slot k) 7.
Proof.
 intro K. pose proof slots as H. cbv zeta in H. apply andb_prop in H as [A _].
 exact (ResultCheck.atw_ok _ _ _ (proj1 (forallb_forall _ _) A k (proj2 (in_seq 33 0 k) ltac:(lia)))).
Qed.
Lemma test_ok i tr:test (ResultCheck.cache mask) i tr=true -> wired (row_at cells) i tr.
Proof.
 induction tr as [o s k|o x X y Y];cbn [test];rewrite !andb_true_iff;intros [[A B] C].
 - apply Nat.ltb_lt in A. exact (conj A (conj (shape _ A) (conj (ResultCheck.drives_ok _ _ _ _ B)
      (ResultCheck.drives_ok _ _ _ _ C)))).
 - exact (conj (ResultCheck.drives_ok _ _ _ _ A) (conj (X B) (Y C))).
Qed.
Lemma cert i:(i<8)%nat ->
 id (root (path i))=id (CsrPathOldLaunch.pin i 4) /\ atwidth (addr i) 6 /\
 indices (path i)=seq 0 33 /\ wired (row_at cells) i (path i).
Proof.
 intro I. assert (W:wired (row_at cells) i (path i)).
 { apply test_ok. pose proof verify as T. cbv zeta in T.
   apply forallb_forall with (x:=i) in T;[exact T|apply in_seq;lia]. }
 pose proof (addr_ok i I) as A.
 do 8 (destruct i;[exact (conj eq_refl (conj A (conj eq_refl W)))|]);lia.
Qed.
End CsrPathOldTree.
