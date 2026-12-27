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
From Huma Require Import HumaDutSqNextControl HumaDutSqNextPermit HumaDutMemReadyPermit
 HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace
 HumaDutReadRoute.
From Huma Require Import HumaDutSqCursor HumaDutStqUpdate HumaDutSqNextCert HumaDutStqDataForward HumaDutArbMarks HumaDutStqDataPath HumaDutRobDoneTally.
Import Stq StqWrite.
From Huma Require Import HumaDutNpcNextGates HumaDutNpcNextExpect HumaDutNpcNextCarry
 HumaDutNpcNextTable HumaDutNpcNextPort HumaDutWbRobCommit HumaDutSqNextWb HumaDutSqNextFields
 HumaDutSqNextEntries HumaDutRobDoneProgress.
From Huma Require Import HumaDutStqCommit HumaDutNpc HumaDutLdEnable HumaDutSqNextGeneration.

From Huma Require Import HumaDutLdOwnerClass HumaDutRobDoneOffers.

From Huma Require Import HumaDutMemReadyStore HumaDutMemReadyRing.


From Huma Require Import HumaDutStqArray.


From Huma Require Import HumaDutStqFastTypeQIdCert.
From Huma Require Import HumaDutRobDoneDispatch.
From Huma Require Import HumaDutRobDoneSend.

From Huma Require HumaStoreChecker.

From Huma Require Import HumaDutSqNextWbPins HumaDutStqArray HumaDutStqRead HumaDutSqWbd HumaDutReadTree.
Module StqFastTypeQPendingCheck.
Import StqUpdate SqNextWbPins.
Record route_pins:=CellPins { top:pin;mid:pin;set1:pin;ext1:pin;pred1:pin;test1:pin;alt:pin;side:pin;sub:pin;set2:pin;ext2:pin;pred2:pin;test2:pin;cont:pin;prev:pin;block:pin;extra:pin;guard:pin;nd:pin }.
Definition route_list:=[(CellPins (Pin 117913 809 212) (Pin 279188 811 78) (Pin 279187 810 150) (Pin 367171 2 298) (Pin 117917 501 186) (Pin 117915 500 19) (Pin 279196 810 46) (Pin 117909 809 211) (Pin 279193 809 536) (Pin 279192 502 575) (Pin 367173 2 300) (Pin 117912 501 798) (Pin 117911 501 185) (Pin 117899 491 29) (Pin 117841 481 785) (Pin 117840 478 64) (Pin 117898 486 228) (Pin 117897 484 70) (Pin 117916 481 786));
(CellPins (Pin 118092 809 210) (Pin 279081 811 77) (Pin 279079 810 149) (Pin 367149 2 276) (Pin 118095 501 188) (Pin 118093 500 20) (Pin 279089 810 43) (Pin 118088 809 209) (Pin 279085 809 531) (Pin 279084 502 576) (Pin 367150 2 277) (Pin 118090 501 799) (Pin 118089 501 187) (Pin 118079 491 30) (Pin 118023 481 787) (Pin 118022 478 66) (Pin 118078 486 229) (Pin 118077 484 71) (Pin 118094 481 788));
(CellPins (Pin 118271 809 208) (Pin 278883 811 76) (Pin 278882 810 148) (Pin 367061 2 188) (Pin 118275 501 190) (Pin 118273 500 21) (Pin 278891 810 40) (Pin 118267 809 207) (Pin 278887 809 526) (Pin 278886 502 577) (Pin 367062 2 189) (Pin 118270 501 800) (Pin 118269 501 189) (Pin 118257 491 31) (Pin 118200 481 789) (Pin 118199 478 68) (Pin 118256 486 230) (Pin 118255 484 72) (Pin 118274 481 790));
(CellPins (Pin 118450 809 206) (Pin 278789 811 75) (Pin 278788 810 147) (Pin 367040 2 167) (Pin 118453 501 192) (Pin 118451 500 22) (Pin 278797 810 37) (Pin 118446 809 205) (Pin 278794 809 521) (Pin 278793 502 578) (Pin 367041 2 168) (Pin 118448 501 801) (Pin 118447 501 191) (Pin 118436 491 32) (Pin 118378 481 791) (Pin 118377 478 70) (Pin 118435 486 231) (Pin 118434 484 73) (Pin 118452 481 792));
(CellPins (Pin 118624 809 204) (Pin 278717 811 74) (Pin 278716 810 146) (Pin 367032 2 159) (Pin 118628 501 194) (Pin 118626 500 23) (Pin 278724 810 34) (Pin 118620 809 203) (Pin 278721 809 516) (Pin 278720 502 579) (Pin 367033 2 160) (Pin 118623 501 802) (Pin 118622 501 193) (Pin 118611 491 33) (Pin 118558 481 793) (Pin 118557 478 72) (Pin 118610 486 232) (Pin 118609 484 74) (Pin 118627 481 794));
(CellPins (Pin 118808 809 202) (Pin 278639 811 73) (Pin 278638 810 145) (Pin 367021 2 148) (Pin 118811 501 196) (Pin 118809 500 24) (Pin 278647 810 31) (Pin 118803 809 201) (Pin 278644 809 511) (Pin 278643 502 580) (Pin 367022 2 149) (Pin 118805 501 803) (Pin 118804 501 195) (Pin 118793 491 34) (Pin 118735 481 795) (Pin 118734 478 74) (Pin 118792 486 233) (Pin 118791 484 75) (Pin 118810 481 796));
(CellPins (Pin 118985 809 200) (Pin 278506 811 72) (Pin 278505 810 144) (Pin 366989 2 116) (Pin 118988 501 198) (Pin 118986 500 25) (Pin 278515 810 28) (Pin 118982 809 199) (Pin 278510 809 506) (Pin 278509 502 581) (Pin 366990 2 117) (Pin 118984 501 804) (Pin 118983 501 197) (Pin 118972 491 35) (Pin 118914 481 797) (Pin 118913 478 76) (Pin 118971 486 234) (Pin 118970 484 76) (Pin 118987 481 798));
(CellPins (Pin 119163 809 198) (Pin 277718 811 71) (Pin 277717 810 143) (Pin 366650 1 2046) (Pin 119166 501 200) (Pin 119164 500 26) (Pin 277726 810 25) (Pin 119159 809 197) (Pin 277722 809 501) (Pin 277721 502 582) (Pin 366651 1 2047) (Pin 119161 501 805) (Pin 119160 501 199) (Pin 119149 491 36) (Pin 119093 481 799) (Pin 119092 478 78) (Pin 119148 486 235) (Pin 119147 484 77) (Pin 119165 481 800));
(CellPins (Pin 119344 809 196) (Pin 277637 811 70) (Pin 277635 810 142) (Pin 366637 1 2033) (Pin 119348 501 202) (Pin 119346 500 27) (Pin 277645 810 22) (Pin 119340 809 195) (Pin 277642 809 496) (Pin 277641 502 583) (Pin 366638 1 2034) (Pin 119343 501 806) (Pin 119342 501 201) (Pin 119330 491 37) (Pin 119271 481 801) (Pin 119270 478 80) (Pin 119329 486 236) (Pin 119328 484 78) (Pin 119347 481 802));
(CellPins (Pin 119521 809 194) (Pin 277555 811 69) (Pin 277554 810 141) (Pin 366624 1 2020) (Pin 119524 501 204) (Pin 119522 500 28) (Pin 277563 810 19) (Pin 119517 809 193) (Pin 277559 809 491) (Pin 277558 502 584) (Pin 366625 1 2021) (Pin 119519 501 807) (Pin 119518 501 203) (Pin 119508 491 38) (Pin 119452 481 803) (Pin 119451 478 82) (Pin 119507 486 237) (Pin 119506 484 79) (Pin 119523 481 804));
(CellPins (Pin 119700 809 192) (Pin 277476 811 68) (Pin 277475 810 140) (Pin 366611 1 2007) (Pin 119704 501 206) (Pin 119702 500 29) (Pin 277483 810 16) (Pin 119696 809 191) (Pin 277480 809 486) (Pin 277479 502 585) (Pin 366612 1 2008) (Pin 119699 501 808) (Pin 119698 501 205) (Pin 119686 491 39) (Pin 119629 481 805) (Pin 119628 478 84) (Pin 119685 486 238) (Pin 119684 484 80) (Pin 119703 481 806));
(CellPins (Pin 119880 809 190) (Pin 277372 811 67) (Pin 277371 810 139) (Pin 366587 1 1983) (Pin 119883 501 208) (Pin 119881 500 30) (Pin 277380 810 13) (Pin 119877 809 189) (Pin 277377 809 481) (Pin 277376 502 586) (Pin 366589 1 1985) (Pin 119879 501 809) (Pin 119878 501 207) (Pin 119867 491 40) (Pin 119810 481 807) (Pin 119809 478 86) (Pin 119866 486 239) (Pin 119865 484 81) (Pin 119882 481 808));
(CellPins (Pin 120058 809 188) (Pin 277286 811 66) (Pin 277285 810 138) (Pin 366569 1 1965) (Pin 120063 501 210) (Pin 120061 500 31) (Pin 277297 810 10) (Pin 120054 809 187) (Pin 277293 809 476) (Pin 277291 502 587) (Pin 366571 1 1967) (Pin 120057 501 810) (Pin 120056 501 209) (Pin 120044 491 41) (Pin 119989 481 809) (Pin 119988 478 88) (Pin 120043 486 240) (Pin 120042 484 82) (Pin 120062 481 810));
(CellPins (Pin 120238 809 186) (Pin 277202 811 65) (Pin 277201 810 137) (Pin 366552 1 1948) (Pin 120241 501 212) (Pin 120239 500 32) (Pin 277209 810 7) (Pin 120234 809 185) (Pin 277206 809 471) (Pin 277205 502 588) (Pin 366553 1 1949) (Pin 120236 501 811) (Pin 120235 501 211) (Pin 120224 491 42) (Pin 120166 481 811) (Pin 120165 478 90) (Pin 120223 486 241) (Pin 120222 484 83) (Pin 120240 481 812));
(CellPins (Pin 120415 809 184) (Pin 277120 811 64) (Pin 277119 810 136) (Pin 366536 1 1932) (Pin 120418 501 214) (Pin 120416 500 33) (Pin 277127 810 4) (Pin 120412 809 183) (Pin 277124 809 466) (Pin 277123 502 589) (Pin 366537 1 1933) (Pin 120414 501 812) (Pin 120413 501 213) (Pin 120402 491 43) (Pin 120347 481 813) (Pin 120346 478 92) (Pin 120401 486 242) (Pin 120400 484 84) (Pin 120417 481 814));
(CellPins (Pin 120595 809 182) (Pin 277044 811 63) (Pin 277043 810 135) (Pin 366523 1 1919) (Pin 120598 501 216) (Pin 120596 500 34) (Pin 277051 810 1) (Pin 120591 809 181) (Pin 277048 809 461) (Pin 277047 502 590) (Pin 366524 1 1920) (Pin 120593 501 813) (Pin 120592 501 215) (Pin 120581 491 44) (Pin 120524 481 815) (Pin 120523 478 94) (Pin 120580 486 243) (Pin 120579 484 85) (Pin 120597 481 816));
(CellPins (Pin 120772 809 180) (Pin 276978 811 62) (Pin 276977 810 134) (Pin 366516 1 1912) (Pin 120776 501 218) (Pin 120774 500 35) (Pin 276985 809 718) (Pin 120768 809 179) (Pin 276982 809 456) (Pin 276981 502 591) (Pin 366517 1 1913) (Pin 120771 501 814) (Pin 120770 501 217) (Pin 120758 491 45) (Pin 120700 481 817) (Pin 120699 478 96) (Pin 120757 486 244) (Pin 120756 484 86) (Pin 120775 481 818));
(CellPins (Pin 120950 809 178) (Pin 276867 811 61) (Pin 276866 810 133) (Pin 366490 1 1886) (Pin 120953 501 220) (Pin 120951 500 36) (Pin 276874 809 715) (Pin 120946 809 177) (Pin 276871 809 451) (Pin 276870 502 592) (Pin 366491 1 1887) (Pin 120948 501 815) (Pin 120947 501 219) (Pin 120936 491 46) (Pin 120882 481 819) (Pin 120881 478 98) (Pin 120935 486 245) (Pin 120934 484 87) (Pin 120952 481 820));
(CellPins (Pin 121131 809 176) (Pin 276790 811 60) (Pin 276789 810 132) (Pin 366478 1 1874) (Pin 121135 501 222) (Pin 121133 500 37) (Pin 276797 809 712) (Pin 121126 809 175) (Pin 276794 809 446) (Pin 276793 502 593) (Pin 366479 1 1875) (Pin 121130 501 816) (Pin 121129 501 221) (Pin 121116 491 47) (Pin 121058 481 821) (Pin 121057 478 100) (Pin 121115 486 246) (Pin 121114 484 88) (Pin 121134 481 822));
(CellPins (Pin 121308 809 174) (Pin 276709 811 59) (Pin 276708 810 131) (Pin 366466 1 1862) (Pin 121311 501 224) (Pin 121309 500 38) (Pin 276716 809 709) (Pin 121304 809 173) (Pin 276713 809 441) (Pin 276712 502 594) (Pin 366467 1 1863) (Pin 121306 501 817) (Pin 121305 501 223) (Pin 121295 491 48) (Pin 121238 481 823) (Pin 121237 478 102) (Pin 121294 486 247) (Pin 121293 484 89) (Pin 121310 481 824));
(CellPins (Pin 121486 809 172) (Pin 276629 811 58) (Pin 276627 810 130) (Pin 366453 1 1849) (Pin 121490 501 226) (Pin 121488 500 39) (Pin 276636 809 706) (Pin 121482 809 171) (Pin 276633 809 436) (Pin 276632 502 595) (Pin 366454 1 1850) (Pin 121485 501 818) (Pin 121484 501 225) (Pin 121472 491 49) (Pin 121415 481 825) (Pin 121414 478 104) (Pin 121471 486 248) (Pin 121470 484 90) (Pin 121489 481 826));
(CellPins (Pin 121667 809 170) (Pin 276477 811 57) (Pin 276476 810 129) (Pin 366430 1 1826) (Pin 121670 501 228) (Pin 121668 500 40) (Pin 276484 809 703) (Pin 121664 809 169) (Pin 276481 809 431) (Pin 276480 502 596) (Pin 366431 1 1827) (Pin 121666 501 819) (Pin 121665 501 227) (Pin 121654 491 50) (Pin 121595 481 827) (Pin 121594 478 106) (Pin 121653 486 249) (Pin 121652 484 91) (Pin 121669 481 828));
(CellPins (Pin 121843 809 168) (Pin 276292 811 56) (Pin 276291 810 128) (Pin 366409 1 1805) (Pin 121847 501 230) (Pin 121845 500 41) (Pin 276299 809 700) (Pin 121839 809 167) (Pin 276296 809 426) (Pin 276295 502 597) (Pin 366410 1 1806) (Pin 121842 501 820) (Pin 121841 501 229) (Pin 121829 491 51) (Pin 121774 481 829) (Pin 121773 478 108) (Pin 121828 486 250) (Pin 121827 484 92) (Pin 121846 481 830));
(CellPins (Pin 122023 809 166) (Pin 276123 811 55) (Pin 276122 810 127) (Pin 366391 1 1787) (Pin 122026 501 232) (Pin 122024 500 42) (Pin 276130 809 697) (Pin 122019 809 165) (Pin 276127 809 421) (Pin 276126 502 598) (Pin 366392 1 1788) (Pin 122021 501 821) (Pin 122020 501 231) (Pin 122009 491 52) (Pin 121951 481 831) (Pin 121950 478 110) (Pin 122008 486 251) (Pin 122007 484 93) (Pin 122025 481 832));
(CellPins (Pin 122201 809 164) (Pin 276055 811 54) (Pin 276054 810 126) (Pin 366380 1 1776) (Pin 122205 501 234) (Pin 122203 500 43) (Pin 276062 809 694) (Pin 122198 809 163) (Pin 276059 809 416) (Pin 276058 502 599) (Pin 366381 1 1777) (Pin 122200 501 822) (Pin 122199 501 233) (Pin 122188 491 53) (Pin 122132 481 833) (Pin 122131 478 112) (Pin 122187 486 252) (Pin 122186 484 94) (Pin 122204 481 834));
(CellPins (Pin 122381 809 162) (Pin 275987 811 53) (Pin 275986 810 125) (Pin 366370 1 1766) (Pin 122384 501 236) (Pin 122382 500 44) (Pin 275994 809 691) (Pin 122376 809 161) (Pin 275991 809 411) (Pin 275990 502 600) (Pin 366371 1 1767) (Pin 122378 501 823) (Pin 122377 501 235) (Pin 122366 491 54) (Pin 122310 481 835) (Pin 122309 478 114) (Pin 122365 486 253) (Pin 122364 484 95) (Pin 122383 481 836));
(CellPins (Pin 122559 809 160) (Pin 275920 811 52) (Pin 275919 810 124) (Pin 366360 1 1756) (Pin 122563 501 238) (Pin 122561 500 45) (Pin 275927 809 688) (Pin 122555 809 159) (Pin 275924 809 406) (Pin 275923 502 601) (Pin 366361 1 1757) (Pin 122558 501 824) (Pin 122557 501 237) (Pin 122545 491 55) (Pin 122487 481 837) (Pin 122486 478 116) (Pin 122544 486 254) (Pin 122543 484 96) (Pin 122562 481 838));
(CellPins (Pin 122734 809 158) (Pin 275848 811 51) (Pin 275847 810 123) (Pin 366346 1 1742) (Pin 122737 501 240) (Pin 122735 500 46) (Pin 275855 809 685) (Pin 122730 809 157) (Pin 275852 809 401) (Pin 275851 502 602) (Pin 366347 1 1743) (Pin 122732 501 825) (Pin 122731 501 239) (Pin 122721 491 56) (Pin 122668 481 839) (Pin 122667 478 118) (Pin 122720 486 255) (Pin 122719 484 97) (Pin 122736 481 840));
(CellPins (Pin 122915 809 156) (Pin 275775 811 50) (Pin 275774 810 122) (Pin 366331 1 1727) (Pin 122919 501 242) (Pin 122917 500 47) (Pin 275783 809 682) (Pin 122911 809 155) (Pin 275780 809 396) (Pin 275779 502 603) (Pin 366332 1 1728) (Pin 122914 501 826) (Pin 122913 501 241) (Pin 122901 491 57) (Pin 122842 481 841) (Pin 122841 478 120) (Pin 122900 486 256) (Pin 122899 484 98) (Pin 122918 481 842));
(CellPins (Pin 123094 809 154) (Pin 275703 811 49) (Pin 275702 810 121) (Pin 366317 1 1713) (Pin 123097 501 244) (Pin 123095 500 48) (Pin 275711 809 679) (Pin 123091 809 153) (Pin 275708 809 391) (Pin 275706 502 604) (Pin 366318 1 1714) (Pin 123093 501 827) (Pin 123092 501 243) (Pin 123081 491 58) (Pin 123023 481 843) (Pin 123022 478 122) (Pin 123080 486 257) (Pin 123079 484 99) (Pin 123096 481 844));
(CellPins (Pin 123271 809 152) (Pin 275627 811 48) (Pin 275626 810 120) (Pin 366301 1 1697) (Pin 123275 501 246) (Pin 123273 500 49) (Pin 275634 809 676) (Pin 123267 809 151) (Pin 275631 809 386) (Pin 275630 502 605) (Pin 366302 1 1698) (Pin 123270 501 828) (Pin 123269 501 245) (Pin 123257 491 59) (Pin 123202 481 845) (Pin 123201 478 124) (Pin 123256 486 258) (Pin 123255 484 100) (Pin 123274 481 846));
(CellPins (Pin 123453 809 150) (Pin 275554 811 47) (Pin 275553 810 119) (Pin 366286 1 1682) (Pin 123456 501 248) (Pin 123454 500 50) (Pin 275562 809 673) (Pin 123449 809 149) (Pin 275558 809 381) (Pin 275557 502 606) (Pin 366287 1 1683) (Pin 123451 501 829) (Pin 123450 501 247) (Pin 123438 491 60) (Pin 123380 481 847) (Pin 123379 478 126) (Pin 123437 486 259) (Pin 123436 484 101) (Pin 123455 481 848));
(CellPins (Pin 123628 809 148) (Pin 275476 811 46) (Pin 275475 810 118) (Pin 366267 1 1663) (Pin 123632 501 250) (Pin 123630 500 51) (Pin 275484 809 670) (Pin 123625 809 147) (Pin 275480 809 376) (Pin 275479 502 607) (Pin 366268 1 1664) (Pin 123627 501 830) (Pin 123626 501 249) (Pin 123615 491 61) (Pin 123559 481 849) (Pin 123558 478 128) (Pin 123614 486 260) (Pin 123613 484 102) (Pin 123631 481 850));
(CellPins (Pin 123808 809 146) (Pin 275405 811 45) (Pin 275403 810 117) (Pin 366254 1 1650) (Pin 123811 501 252) (Pin 123809 500 52) (Pin 275413 809 667) (Pin 123804 809 145) (Pin 275409 809 371) (Pin 275408 502 608) (Pin 366255 1 1651) (Pin 123806 501 831) (Pin 123805 501 251) (Pin 123794 491 62) (Pin 123736 481 851) (Pin 123735 478 130) (Pin 123793 486 261) (Pin 123792 484 103) (Pin 123810 481 852));
(CellPins (Pin 123987 809 144) (Pin 275327 811 44) (Pin 275326 810 116) (Pin 366235 1 1631) (Pin 123990 501 254) (Pin 123988 500 53) (Pin 275336 809 664) (Pin 123984 809 143) (Pin 275332 809 366) (Pin 275331 502 609) (Pin 366237 1 1633) (Pin 123986 501 832) (Pin 123985 501 253) (Pin 123975 491 63) (Pin 123916 481 853) (Pin 123915 478 132) (Pin 123974 486 262) (Pin 123973 484 104) (Pin 123989 481 854));
(CellPins (Pin 124165 809 142) (Pin 275256 811 43) (Pin 275255 810 115) (Pin 366222 1 1618) (Pin 124168 501 256) (Pin 124166 500 54) (Pin 275263 809 661) (Pin 124161 809 141) (Pin 275260 809 361) (Pin 275259 502 610) (Pin 366223 1 1619) (Pin 124163 501 833) (Pin 124162 501 255) (Pin 124151 491 64) (Pin 124096 481 855) (Pin 124095 478 134) (Pin 124150 486 263) (Pin 124149 484 105) (Pin 124167 481 856));
(CellPins (Pin 124344 809 140) (Pin 275181 811 42) (Pin 275180 810 114) (Pin 366205 1 1601) (Pin 124348 501 258) (Pin 124346 500 55) (Pin 275189 809 658) (Pin 124340 809 139) (Pin 275186 809 356) (Pin 275185 502 611) (Pin 366207 1 1603) (Pin 124343 501 834) (Pin 124342 501 257) (Pin 124330 491 65) (Pin 124272 481 857) (Pin 124271 478 136) (Pin 124329 486 264) (Pin 124328 484 106) (Pin 124347 481 858));
(CellPins (Pin 124522 809 138) (Pin 275104 811 41) (Pin 275103 810 113) (Pin 366186 1 1582) (Pin 124525 501 260) (Pin 124523 500 56) (Pin 275112 809 655) (Pin 124519 809 137) (Pin 275109 809 351) (Pin 275108 502 612) (Pin 366188 1 1584) (Pin 124521 501 835) (Pin 124520 501 259) (Pin 124509 491 66) (Pin 124454 481 859) (Pin 124453 478 138) (Pin 124508 486 265) (Pin 124507 484 107) (Pin 124524 481 860));
(CellPins (Pin 124701 809 136) (Pin 275033 811 40) (Pin 275032 810 112) (Pin 366174 1 1570) (Pin 124705 501 262) (Pin 124703 500 57) (Pin 275040 809 652) (Pin 124697 809 135) (Pin 275037 809 346) (Pin 275036 502 613) (Pin 366175 1 1571) (Pin 124700 501 836) (Pin 124699 501 261) (Pin 124687 491 67) (Pin 124630 481 861) (Pin 124629 478 140) (Pin 124686 486 266) (Pin 124685 484 108) (Pin 124704 481 862));
(CellPins (Pin 124879 809 134) (Pin 274956 811 39) (Pin 274955 810 111) (Pin 366160 1 1556) (Pin 124882 501 264) (Pin 124880 500 58) (Pin 274964 809 649) (Pin 124875 809 133) (Pin 274961 809 341) (Pin 274960 502 614) (Pin 366162 1 1558) (Pin 124877 501 837) (Pin 124876 501 263) (Pin 124865 491 68) (Pin 124807 481 863) (Pin 124806 478 142) (Pin 124864 486 267) (Pin 124863 484 109) (Pin 124881 481 864));
(CellPins (Pin 125055 809 132) (Pin 274884 811 38) (Pin 274883 810 110) (Pin 366148 1 1544) (Pin 125059 501 266) (Pin 125057 500 59) (Pin 274891 809 646) (Pin 125051 809 131) (Pin 274888 809 336) (Pin 274887 502 615) (Pin 366149 1 1545) (Pin 125054 501 838) (Pin 125053 501 265) (Pin 125041 491 69) (Pin 124988 481 865) (Pin 124987 478 144) (Pin 125040 486 268) (Pin 125039 484 110) (Pin 125058 481 866));
(CellPins (Pin 125235 809 130) (Pin 274809 811 37) (Pin 274808 810 109) (Pin 366134 1 1530) (Pin 125238 501 268) (Pin 125236 500 60) (Pin 274816 809 643) (Pin 125231 809 129) (Pin 274813 809 331) (Pin 274812 502 616) (Pin 366135 1 1531) (Pin 125233 501 839) (Pin 125232 501 267) (Pin 125221 491 70) (Pin 125163 481 867) (Pin 125162 478 146) (Pin 125220 486 269) (Pin 125219 484 111) (Pin 125237 481 868));
(CellPins (Pin 125420 809 128) (Pin 274734 811 36) (Pin 274733 810 108) (Pin 366119 1 1515) (Pin 125424 501 270) (Pin 125422 500 61) (Pin 274742 809 640) (Pin 125416 809 127) (Pin 274738 809 326) (Pin 274737 502 617) (Pin 366120 1 1516) (Pin 125419 501 840) (Pin 125418 501 269) (Pin 125406 491 71) (Pin 125348 481 869) (Pin 125347 478 148) (Pin 125405 486 270) (Pin 125404 484 112) (Pin 125423 481 870));
(CellPins (Pin 125601 809 126) (Pin 274660 811 35) (Pin 274659 810 107) (Pin 366104 1 1500) (Pin 125604 501 272) (Pin 125602 500 62) (Pin 274667 809 637) (Pin 125597 809 125) (Pin 274664 809 321) (Pin 274663 502 618) (Pin 366105 1 1501) (Pin 125599 501 841) (Pin 125598 501 271) (Pin 125588 491 72) (Pin 125531 481 871) (Pin 125530 478 150) (Pin 125587 486 271) (Pin 125586 484 113) (Pin 125603 481 872));
(CellPins (Pin 125776 809 124) (Pin 274587 811 34) (Pin 274586 810 106) (Pin 366089 1 1485) (Pin 125780 501 274) (Pin 125778 500 63) (Pin 274595 809 634) (Pin 125772 809 123) (Pin 274592 809 316) (Pin 274591 502 619) (Pin 366090 1 1486) (Pin 125775 501 842) (Pin 125774 501 273) (Pin 125761 491 73) (Pin 125707 481 873) (Pin 125706 478 152) (Pin 125760 486 272) (Pin 125759 484 114) (Pin 125779 481 874));
(CellPins (Pin 125958 809 122) (Pin 274514 811 33) (Pin 274513 810 105) (Pin 366074 1 1470) (Pin 125961 501 276) (Pin 125959 500 64) (Pin 274522 809 631) (Pin 125954 809 121) (Pin 274518 809 311) (Pin 274517 502 620) (Pin 366075 1 1471) (Pin 125956 501 843) (Pin 125955 501 275) (Pin 125944 491 74) (Pin 125886 481 875) (Pin 125885 478 154) (Pin 125943 486 273) (Pin 125942 484 115) (Pin 125960 481 876));
(CellPins (Pin 126134 809 120) (Pin 274441 811 32) (Pin 274440 810 104) (Pin 366060 1 1456) (Pin 126138 501 278) (Pin 126136 500 65) (Pin 274449 809 628) (Pin 126130 809 119) (Pin 274446 809 306) (Pin 274445 502 621) (Pin 366062 1 1458) (Pin 126133 501 844) (Pin 126132 501 277) (Pin 126120 491 75) (Pin 126061 481 877) (Pin 126060 478 156) (Pin 126119 486 274) (Pin 126118 484 116) (Pin 126137 481 878));
(CellPins (Pin 126309 809 118) (Pin 274370 811 31) (Pin 274369 810 103) (Pin 366049 1 1445) (Pin 126312 501 280) (Pin 126310 500 66) (Pin 274377 809 625) (Pin 126306 809 117) (Pin 274374 809 301) (Pin 274373 502 622) (Pin 366050 1 1446) (Pin 126308 501 845) (Pin 126307 501 279) (Pin 126297 491 76) (Pin 126243 481 879) (Pin 126242 478 158) (Pin 126296 486 275) (Pin 126295 484 117) (Pin 126311 481 880));
(CellPins (Pin 126488 809 116) (Pin 274296 811 30) (Pin 274295 810 102) (Pin 366037 1 1433) (Pin 126492 501 282) (Pin 126490 500 67) (Pin 274304 809 622) (Pin 126484 809 115) (Pin 274301 809 296) (Pin 274300 502 623) (Pin 366038 1 1434) (Pin 126487 501 846) (Pin 126486 501 281) (Pin 126474 491 77) (Pin 126419 481 881) (Pin 126418 478 160) (Pin 126473 486 276) (Pin 126472 484 118) (Pin 126491 481 882));
(CellPins (Pin 126665 809 114) (Pin 274222 811 29) (Pin 274221 810 101) (Pin 366025 1 1421) (Pin 126668 501 284) (Pin 126666 500 68) (Pin 274230 809 619) (Pin 126661 809 113) (Pin 274227 809 291) (Pin 274225 502 624) (Pin 366026 1 1422) (Pin 126663 501 847) (Pin 126662 501 283) (Pin 126651 491 78) (Pin 126594 481 883) (Pin 126593 478 162) (Pin 126650 486 277) (Pin 126649 484 119) (Pin 126667 481 884));
(CellPins (Pin 126843 809 112) (Pin 274148 811 28) (Pin 274147 810 100) (Pin 366013 1 1409) (Pin 126846 501 286) (Pin 126844 500 69) (Pin 274156 809 616) (Pin 126840 809 111) (Pin 274152 809 286) (Pin 274151 502 625) (Pin 366014 1 1410) (Pin 126842 501 848) (Pin 126841 501 285) (Pin 126831 491 79) (Pin 126773 481 885) (Pin 126772 478 164) (Pin 126830 486 278) (Pin 126829 484 120) (Pin 126845 481 886));
(CellPins (Pin 127019 809 110) (Pin 274073 811 27) (Pin 274072 810 99) (Pin 366001 1 1397) (Pin 127022 501 288) (Pin 127020 500 70) (Pin 274081 809 613) (Pin 127015 809 109) (Pin 274078 809 281) (Pin 274077 502 626) (Pin 366002 1 1398) (Pin 127017 501 849) (Pin 127016 501 287) (Pin 127005 491 80) (Pin 126948 481 887) (Pin 126947 478 166) (Pin 127004 486 279) (Pin 127003 484 121) (Pin 127021 481 888));
(CellPins (Pin 127194 809 108) (Pin 274000 811 26) (Pin 273999 810 98) (Pin 365991 1 1387) (Pin 127198 501 290) (Pin 127196 500 71) (Pin 274007 809 610) (Pin 127190 809 107) (Pin 274004 809 276) (Pin 274003 502 627) (Pin 365992 1 1388) (Pin 127193 501 850) (Pin 127192 501 289) (Pin 127181 491 81) (Pin 127127 481 889) (Pin 127126 478 168) (Pin 127180 486 280) (Pin 127179 484 122) (Pin 127197 481 890));
(CellPins (Pin 127376 809 106) (Pin 273918 811 25) (Pin 273916 810 97) (Pin 365975 1 1371) (Pin 127379 501 292) (Pin 127377 500 72) (Pin 273926 809 607) (Pin 127372 809 105) (Pin 273923 809 271) (Pin 273922 502 628) (Pin 365977 1 1373) (Pin 127374 501 851) (Pin 127373 501 291) (Pin 127362 491 82) (Pin 127303 481 891) (Pin 127302 478 170) (Pin 127361 486 281) (Pin 127360 484 123) (Pin 127378 481 892));
(CellPins (Pin 127551 809 104) (Pin 273841 811 24) (Pin 273840 810 96) (Pin 365958 1 1354) (Pin 127555 501 294) (Pin 127553 500 73) (Pin 273850 809 604) (Pin 127547 809 103) (Pin 273847 809 266) (Pin 273846 502 629) (Pin 365960 1 1356) (Pin 127550 501 852) (Pin 127549 501 293) (Pin 127537 491 83) (Pin 127479 481 893) (Pin 127478 478 172) (Pin 127536 486 282) (Pin 127535 484 124) (Pin 127554 481 894));
(CellPins (Pin 127729 809 102) (Pin 273765 811 23) (Pin 273764 810 95) (Pin 365941 1 1337) (Pin 127732 501 296) (Pin 127730 500 74) (Pin 273774 809 601) (Pin 127725 809 101) (Pin 273770 809 261) (Pin 273769 502 630) (Pin 365943 1 1339) (Pin 127727 501 853) (Pin 127726 501 295) (Pin 127715 491 84) (Pin 127662 481 895) (Pin 127661 478 174) (Pin 127714 486 283) (Pin 127713 484 125) (Pin 127731 481 896));
(CellPins (Pin 127888 809 100) (Pin 273688 811 22) (Pin 273687 810 94) (Pin 365925 1 1321) (Pin 127891 501 298) (Pin 127889 500 75) (Pin 273696 809 598) (Pin 127885 809 99) (Pin 273693 809 256) (Pin 273692 502 631) (Pin 365927 1 1323) (Pin 127887 501 854) (Pin 127886 501 297) (Pin 127876 491 85) (Pin 127824 481 897) (Pin 127823 478 176) (Pin 127875 486 284) (Pin 127874 484 126) (Pin 127890 481 898));
(CellPins (Pin 128044 809 98) (Pin 273615 811 21) (Pin 273613 810 93) (Pin 365915 1 1311) (Pin 128047 501 300) (Pin 128045 500 76) (Pin 273622 809 595) (Pin 128041 809 97) (Pin 273619 809 251) (Pin 273618 502 632) (Pin 365916 1 1312) (Pin 128043 501 855) (Pin 128042 501 299) (Pin 128032 491 86) (Pin 127980 481 899) (Pin 127979 478 178) (Pin 128031 486 285) (Pin 128030 484 127) (Pin 128046 481 900));
(CellPins (Pin 128200 809 96) (Pin 273523 811 20) (Pin 273522 810 92) (Pin 365901 1 1297) (Pin 128203 501 302) (Pin 128201 500 77) (Pin 273531 809 592) (Pin 128197 809 95) (Pin 273527 809 246) (Pin 273526 502 633) (Pin 365902 1 1298) (Pin 128199 501 856) (Pin 128198 501 301) (Pin 128188 491 87) (Pin 128137 481 901) (Pin 128136 478 180) (Pin 128187 486 286) (Pin 128186 484 128) (Pin 128202 481 902));
(CellPins (Pin 128357 809 94) (Pin 273440 811 19) (Pin 273439 810 91) (Pin 365889 1 1285) (Pin 128360 501 304) (Pin 128358 500 78) (Pin 273448 809 589) (Pin 128354 809 93) (Pin 273444 809 241) (Pin 273443 502 634) (Pin 365890 1 1286) (Pin 128356 501 857) (Pin 128355 501 303) (Pin 128345 491 88) (Pin 128294 481 903) (Pin 128293 478 182) (Pin 128344 486 287) (Pin 128343 484 129) (Pin 128359 481 904));
(CellPins (Pin 128513 809 220) (Pin 360171 811 82) (Pin 360170 810 154) (Pin 395009 14 836) (Pin 128516 501 306) (Pin 128514 500 79) (Pin 360179 810 58) (Pin 128510 809 219) (Pin 360176 809 556) (Pin 360175 502 635) (Pin 395011 14 838) (Pin 128512 501 858) (Pin 128511 501 305) (Pin 128501 491 89) (Pin 128449 481 905) (Pin 128448 478 184) (Pin 128500 486 288) (Pin 128499 484 130) (Pin 128515 481 906));
(CellPins (Pin 128675 809 218) (Pin 360098 811 81) (Pin 360097 810 153) (Pin 394995 14 822) (Pin 128678 501 308) (Pin 128676 500 80) (Pin 360107 810 55) (Pin 128672 809 217) (Pin 360103 809 551) (Pin 360102 502 636) (Pin 394996 14 823) (Pin 128674 501 859) (Pin 128673 501 307) (Pin 128663 491 90) (Pin 128612 481 907) (Pin 128611 478 186) (Pin 128662 486 289) (Pin 128661 484 131) (Pin 128677 481 908));
(CellPins (Pin 128843 809 216) (Pin 360024 811 80) (Pin 360023 810 152) (Pin 394979 14 806) (Pin 128847 501 310) (Pin 128845 500 81) (Pin 360032 810 52) (Pin 128839 809 215) (Pin 360029 809 546) (Pin 360028 502 637) (Pin 394981 14 808) (Pin 128842 501 860) (Pin 128841 501 309) (Pin 128830 491 91) (Pin 128775 481 909) (Pin 128774 478 188) (Pin 128829 486 290) (Pin 128828 484 132) (Pin 128846 481 910));
(CellPins (Pin 129021 809 214) (Pin 359941 811 79) (Pin 359940 810 151) (Pin 394967 14 794) (Pin 129024 501 312) (Pin 129022 500 82) (Pin 359949 810 49) (Pin 129017 809 213) (Pin 359946 809 541) (Pin 359945 502 638) (Pin 394968 14 795) (Pin 129019 501 861) (Pin 129018 501 311) (Pin 129007 491 92) (Pin 128950 481 911) (Pin 128949 478 190) (Pin 129006 486 291) (Pin 129005 484 133) (Pin 129023 481 912))].
Definition line q:=nth (Z.to_nat q) route_list (hd (CellPins (Pin 0 0 0) (Pin 0 0 0) (Pin 0 0 0) (Pin 0 0 0) (Pin 0 0 0) (Pin 0 0 0) (Pin 0 0 0) (Pin 0 0 0) (Pin 0 0 0) (Pin 0 0 0) (Pin 0 0 0) (Pin 0 0 0) (Pin 0 0 0) (Pin 0 0 0) (Pin 0 0 0) (Pin 0 0 0) (Pin 0 0 0) (Pin 0 0 0) (Pin 0 0 0)) route_list).
Definition row (f:WbRobMask.lookup_fn) p e:=
 match f (pg p) (ix p) with
 | Some (RV.Eqn k w false None x) => (k =? id p) && (w =? 1) && StqFastTypeQIdCert.same x (RV.resize 1 e)
 | _ => false end.
Definition wires f q:=let w:=line q in
 row f (b5 (route q)) (VExprCond (ref (top w)) (ref (mid w)) (ref (alt w))) &&
 row f (mid w) (VExprCond (ref (top w)) (ref (set1 w)) (ref (ext1 w))) &&
 row f (set1 w) (VExprCond (ref (pred1 w)) (RV.lit 1 1) (ref (alt w))) &&
 row f (pred1 w) (VExprBinOp VBinLAnd (ref (test1 w)) (ref (nd w))) &&
 row f (alt w) (VExprCond (ref (side w)) (ref (sub w)) (ref (cont w))) &&
 row f (sub w) (VExprCond (ref (side w)) (ref (set2 w)) (ref (ext2 w))) &&
 row f (set2 w) (VExprCond (ref (pred2 w)) (RV.lit 1 1) (ref (cont w))) &&
 row f (pred2 w) (VExprBinOp VBinLAnd (ref (test2 w)) (ref (nd w))) &&
 row f (cont w) (VExprBinOp VBinBOr (ref (prev w)) (ref (extra w))) &&
 row f (prev w) (VExprBinOp VBinBAnd (ref (old q 24)) (ref (block w))) &&
 row f (block w) (VExprUniOp VUniNot (action q)) &&
 row f (extra w) (VExprBinOp VBinLAnd (ref (guard w)) (ref (nd w))) &&
 row f (nd w) (VExprUniOp VUniNot (ref (done (route q)))).
Definition net q:=let w:=line q in
 drives (b5 (route q)) 1 (VExprCond (ref (top w)) (ref (mid w)) (ref (alt w))) /\
 drives (mid w) 1 (VExprCond (ref (top w)) (ref (set1 w)) (ref (ext1 w))) /\
 drives (set1 w) 1 (VExprCond (ref (pred1 w)) (RV.lit 1 1) (ref (alt w))) /\
 drives (pred1 w) 1 (VExprBinOp VBinLAnd (ref (test1 w)) (ref (nd w))) /\
 drives (alt w) 1 (VExprCond (ref (side w)) (ref (sub w)) (ref (cont w))) /\
 drives (sub w) 1 (VExprCond (ref (side w)) (ref (set2 w)) (ref (ext2 w))) /\
 drives (set2 w) 1 (VExprCond (ref (pred2 w)) (RV.lit 1 1) (ref (cont w))) /\
 drives (pred2 w) 1 (VExprBinOp VBinLAnd (ref (test2 w)) (ref (nd w))) /\
 drives (cont w) 1 (VExprBinOp VBinBOr (ref (prev w)) (ref (extra w))) /\
 drives (prev w) 1 (VExprBinOp VBinBAnd (ref (old q 24)) (ref (block w))) /\
 drives (block w) 1 (VExprUniOp VUniNot (action q)) /\
 drives (extra w) 1 (VExprBinOp VBinLAnd (ref (guard w)) (ref (nd w))) /\
 drives (nd w) 1 (VExprUniOp VUniNot (ref (done (route q)))).
Definition fields (f:WbRobMask.lookup_fn) q:=let w:=line q in
 member f (top w) 1 /\
 member f (side w) 1 /\
 member f (mid w) 1 /\
 member f (sub w) 1 /\
 member f (guard w) 1 /\
 member f (test1 w) 1 /\
 member f (test2 w) 1 /\
 StqRead.routed_input (ext1 w) /\ StqRead.routed_input (ext2 w) /\ latch f q 24 5.
Local Notation memo:=(WbRobMask.cache [478;481;484;486;491;500;501;502;809;810;811;856;857]%nat).
Lemma all : (let f:=memo in forallb (fun i=>wires f (Z.of_nat i)) (seq 0 64))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma test p e : row memo p e =true -> drives p 1 e.
Proof.
 unfold row. rewrite WbRobMask.cache_ok. unfold drives.
 destruct (row_at cells _ _) as [[j u [] [a|] y]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X]. now rewrite (StqFastTypeQIdCert.sound _ _ X).
Qed.
Local Opaque route_list SqNextWbPins.ports.
Theorem checked q : 0<=q<64 -> net q.
Proof.
 intro Q. pose proof all as C. cbv zeta in C. apply forallb_forall with (x:=Z.to_nat q) in C;[|apply in_seq;lia].
 rewrite Z2Nat.id in C by lia. unfold wires in C. cbv zeta in C.
 apply andb_prop in C. destruct C as [C D12].
 apply andb_prop in C. destruct C as [C D11].
 apply andb_prop in C. destruct C as [C D10].
 apply andb_prop in C. destruct C as [C D9].
 apply andb_prop in C. destruct C as [C D8].
 apply andb_prop in C. destruct C as [C D7].
 apply andb_prop in C. destruct C as [C D6].
 apply andb_prop in C. destruct C as [C D5].
 apply andb_prop in C. destruct C as [C D4].
 apply andb_prop in C. destruct C as [C D3].
 apply andb_prop in C. destruct C as [C D2].
 apply andb_prop in C. destruct C as [C D1].
 unfold net. cbv zeta. refine (conj (test _ _ C) (conj (test _ _ D1) (conj (test _ _ D2) (conj (test _ _ D3) (conj (test _ _ D4) (conj (test _ _ D5) (conj (test _ _ D6) (conj (test _ _ D7) (conj (test _ _ D8) (conj (test _ _ D9) (conj (test _ _ D10) (conj (test _ _ D11) (test _ _ D12))))))))))))).
Qed.
Definition verify f ns:=fold_right (fun n P=>fields f (Z.of_nat n) /\ P) True ns.
Lemma layout : verify memo (seq 0 64).
Proof. vm_compute. do 64 (split;[repeat constructor|]). exact I. Qed.
Lemma cert q : 0<=q<64 -> fields (row_at cells) q.
Proof.
 intro Q. assert (R:forall ns,verify memo ns -> In (Z.to_nat q) ns -> fields memo q).
 { induction ns as [|n ns IH];intros M N;[contradiction|].
   destruct M as [A B]. destruct N as [->|N];[now rewrite Z2Nat.id in A by lia|exact (IH B N)]. }
 pose proof (R _ layout ltac:(apply in_seq;lia)) as C. unfold fields,latch,member in C.
 repeat rewrite WbRobMask.cache_ok in C. exact C.
Qed.
End StqFastTypeQPendingCheck.
