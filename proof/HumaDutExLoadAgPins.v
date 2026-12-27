From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
From Huma Require Import HumaDutDest HumaDutReclaim.
Import StqUpdate.
From Huma Require Import HumaDutSqNextEntries.
Import SqNextEntries.
From Huma Require Import HumaDutSqNextCert HumaDutSqNextAlloc.
Import SqNextCert SqNextAlloc.
From Huma Require Import HumaDutSqNextValid HumaDutSqNextFields HumaDutRetire.
Import SqNextValid.
From Huma Require Import HumaDutSqNormal HumaDutNoWrite HumaDutLdStep HumaDutRdStep HumaDutChecker
  HumaDutRead HumaDutReadLanes HumaDutReadZero HumaDutRetire HumaDutFetchLine HumaDutLdTrace HumaDutCapture0.
From Huma Require Import HumaDutMemStep HumaDutStqDataHistory HumaDutStqDataBridge.
From Huma Require Import HumaDutStqDataMem HumaDutSqNextPermit.
From Huma Require Import HumaDutSqNextMem HumaDutStqDataIssue HumaDutStqDataExecute.
From Huma Require Import HumaDutStqDataFinal.
From Huma Require Import HumaDutSqNextUpdate HumaDutSqNextDispatch HumaDutPriority HumaDutRobDonePhysical.
Import SqNextUpdate SqNextDispatch.
From Huma Require Import HumaDutSqNextReplay HumaDutSqNextWaveCert HumaDutSqNextWaves
 HumaDutSqNextMonitors HumaDutSqNextSignals HumaDutSqNextCollision.
From Huma Require Import HumaDutSqNextGeneration.
Import SqNextGeneration SqNextSignals.
From Huma Require Import HumaDutExLoadMux HumaDutExLoadArray HumaDutExLoadMeta
 HumaDutExLoadObserver HumaDutExLoadPort HumaDutExLoadQueue HumaDutExLoadResponse
 HumaDutExLoadFinal HumaDutReadZero HumaDutPc.
Import SqNextSensors SqNextSignals.
From Huma Require Import HumaDutLdOwnerRead.
Import LdOwnerRead.
From Huma Require Import HumaDutLdOwnerPins.
Import LdOwnerPins.
From Huma Require Import HumaDutLdOwnerUpdate HumaDutSqNextOwnership.
Import LdOwnerUpdate.
From Huma Require Import HumaDutLdOwnerHistory.
From Huma Require Import HumaDutExLoadAgCheck.
Module ExLoadAgPins.
Import ExLoadAgCheck.
Definition point k p n := Pin k (Z.to_nat p) (Z.to_nat n).
Record row := Row { func:pin; all_d:pin; gate:pin; unused:pin; accept_d:pin; accept:pin; ag:pin; dest:pin; va:pin; pav:pin; pa:pin; extra:pin; misc:pin; lr:pin; result_d:pin; snap:pin }.
Definition rows := [
 Row (point 245622 855 771) (point 358427 838 454) (point 358421 753 244) (point 394177 14 4) (point 358420 328 113) (point 129973 308 14) (point 358791 324 68) (point 245620 855 769) (point 245639 855 788) (point 245626 855 775) (point 245627 855 776) (point 358419 797 625) (point 358415 797 624) (point 358423 753 245) (point 358417 838 283) (point 358426 753 246);
 Row (point 245897 855 1046) (point 357983 838 452) (point 357977 753 249) (point 393988 13 2123) (point 357976 328 117) (point 130386 308 16) (point 358348 324 69) (point 245895 855 1044) (point 245914 855 1063) (point 245901 855 1050) (point 245902 855 1051) (point 357975 797 621) (point 357969 797 620) (point 357979 753 250) (point 357973 838 281) (point 357982 753 251);
 Row (point 246172 855 1321) (point 357574 838 450) (point 357569 753 254) (point 393807 13 1942) (point 357568 328 121) (point 130800 308 17) (point 357910 324 70) (point 246170 855 1319) (point 246189 855 1338) (point 246176 855 1325) (point 246177 855 1326) (point 357566 797 619) (point 357562 797 618) (point 357571 753 255) (point 357564 838 279) (point 357573 753 256);
 Row (point 246447 855 1596) (point 357144 838 448) (point 357139 753 259) (point 393607 13 1742) (point 357138 328 125) (point 131213 308 18) (point 357495 324 71) (point 246445 855 1594) (point 246464 855 1613) (point 246451 855 1600) (point 246452 855 1601) (point 357137 797 617) (point 357132 797 616) (point 357141 753 260) (point 357134 838 277) (point 357143 753 261);
 Row (point 246722 856 212) (point 356724 838 446) (point 356718 753 264) (point 393418 13 1553) (point 356717 328 129) (point 131603 308 19) (point 357070 324 72) (point 246720 856 210) (point 246739 856 229) (point 246726 856 216) (point 246727 856 217) (point 356716 797 615) (point 356711 797 614) (point 356721 753 265) (point 356714 838 275) (point 356723 753 266);
 Row (point 246997 856 487) (point 356273 838 444) (point 356267 753 269) (point 393199 13 1334) (point 356266 328 133) (point 132024 308 20) (point 356652 324 73) (point 246995 856 485) (point 247014 856 504) (point 247001 856 491) (point 247002 856 492) (point 356265 797 613) (point 356261 797 612) (point 356270 753 270) (point 356263 838 273) (point 356272 753 271);
 Row (point 247122 856 612) (point 355826 838 442) (point 355821 753 274) (point 392997 13 1132) (point 355820 328 137) (point 132423 308 21) (point 356194 324 74) (point 247120 856 610) (point 247139 856 629) (point 247126 856 616) (point 247127 856 617) (point 355819 797 611) (point 355815 797 610) (point 355823 753 275) (point 355817 838 271) (point 355825 753 276);
 Row (point 247147 856 637) (point 355376 838 440) (point 355371 753 279) (point 392804 13 939) (point 355370 328 141) (point 132787 308 22) (point 355746 324 75) (point 247145 856 635) (point 247164 856 654) (point 247151 856 641) (point 247152 856 642) (point 355369 797 609) (point 355364 797 608) (point 355373 753 280) (point 355366 838 269) (point 355375 753 281);
 Row (point 247172 856 662) (point 354921 838 438) (point 354916 753 284) (point 392603 13 738) (point 354914 328 145) (point 133180 308 23) (point 355295 324 76) (point 247170 856 660) (point 247189 856 679) (point 247176 856 666) (point 247177 856 667) (point 354913 797 607) (point 354909 797 606) (point 354918 753 285) (point 354911 838 267) (point 354920 753 286);
 Row (point 247197 856 687) (point 354472 838 436) (point 354467 753 289) (point 392425 13 560) (point 354466 328 149) (point 133578 308 24) (point 354840 324 77) (point 247195 856 685) (point 247214 856 704) (point 247201 856 691) (point 247202 856 692) (point 354465 797 605) (point 354460 797 604) (point 354469 753 290) (point 354462 838 265) (point 354471 753 291);
 Row (point 245647 855 796) (point 354044 838 432) (point 354039 753 294) (point 392242 13 377) (point 354038 328 153) (point 133971 308 25) (point 354391 324 78) (point 245645 855 794) (point 245664 855 813) (point 245651 855 800) (point 245652 855 801) (point 354037 797 603) (point 354033 797 602) (point 354041 753 295) (point 354035 838 261) (point 354043 753 296);
 Row (point 245672 855 821) (point 353618 838 430) (point 353612 753 299) (point 392053 13 188) (point 353611 328 157) (point 134409 308 26) (point 353975 324 79) (point 245670 855 819) (point 245689 855 838) (point 245676 855 825) (point 245677 855 826) (point 353610 797 601) (point 353605 797 600) (point 353614 753 300) (point 353608 838 259) (point 353617 753 301);
 Row (point 245697 855 846) (point 353207 838 428) (point 353201 753 304) (point 391873 13 8) (point 353200 328 161) (point 134841 308 27) (point 353538 324 80) (point 245695 855 844) (point 245714 855 863) (point 245701 855 850) (point 245702 855 851) (point 353199 797 597) (point 353194 797 596) (point 353203 753 305) (point 353196 838 257) (point 353205 753 306);
 Row (point 245722 855 871) (point 352775 838 426) (point 352770 753 309) (point 391676 12 2118) (point 352769 328 165) (point 135241 308 28) (point 353134 324 81) (point 245720 855 869) (point 245739 855 888) (point 245726 855 875) (point 245727 855 876) (point 352768 797 595) (point 352764 797 594) (point 352772 753 310) (point 352766 838 255) (point 352774 753 311);
 Row (point 245747 855 896) (point 352367 838 424) (point 352361 753 314) (point 391494 12 1936) (point 352360 328 169) (point 135623 308 29) (point 352700 324 82) (point 245745 855 894) (point 245764 855 913) (point 245751 855 900) (point 245752 855 901) (point 352359 797 593) (point 352354 797 592) (point 352364 753 315) (point 352357 838 253) (point 352366 753 316);
 Row (point 245772 855 921) (point 351910 838 422) (point 351905 753 319) (point 391279 12 1721) (point 351904 328 173) (point 136025 308 30) (point 352283 324 83) (point 245770 855 919) (point 245789 855 938) (point 245776 855 925) (point 245777 855 926) (point 351902 797 591) (point 351898 797 590) (point 351907 753 320) (point 351900 838 251) (point 351909 753 321);
 Row (point 245797 855 946) (point 351462 838 420) (point 351457 753 324) (point 391075 12 1517) (point 351456 328 177) (point 136408 308 31) (point 351832 324 84) (point 245795 855 944) (point 245814 855 963) (point 245801 855 950) (point 245802 855 951) (point 351455 797 589) (point 351450 797 588) (point 351459 753 325) (point 351453 838 249) (point 351461 753 326);
 Row (point 245822 855 971) (point 351018 838 418) (point 351012 753 329) (point 390880 12 1322) (point 351011 328 181) (point 136846 308 32) (point 351382 324 85) (point 245820 855 969) (point 245839 855 988) (point 245826 855 975) (point 245827 855 976) (point 351010 797 587) (point 351005 797 586) (point 351014 753 330) (point 351007 838 247) (point 351016 753 331);
 Row (point 245847 855 996) (point 350553 838 416) (point 350548 753 334) (point 390679 12 1121) (point 350547 328 185) (point 137281 308 33) (point 350937 324 86) (point 245845 855 994) (point 245864 855 1013) (point 245851 855 1000) (point 245852 855 1001) (point 350546 797 585) (point 350541 797 584) (point 350550 753 335) (point 350543 838 245) (point 350552 753 336);
 Row (point 245872 855 1021) (point 350109 838 414) (point 350103 753 339) (point 390504 12 946) (point 350102 328 189) (point 137685 308 34) (point 350477 324 87) (point 245870 855 1019) (point 245889 855 1038) (point 245876 855 1025) (point 245877 855 1026) (point 350101 797 583) (point 350097 797 582) (point 350105 753 340) (point 350099 838 243) (point 350108 753 341);
 Row (point 245922 855 1071) (point 349659 838 410) (point 349654 753 344) (point 390323 12 765) (point 349653 328 193) (point 138065 308 35) (point 350028 324 88) (point 245920 855 1069) (point 245939 855 1088) (point 245926 855 1075) (point 245927 855 1076) (point 349652 797 581) (point 349648 797 580) (point 349656 753 345) (point 349650 838 239) (point 349658 753 346);
 Row (point 245947 855 1096) (point 349223 838 408) (point 349218 753 349) (point 390140 12 582) (point 349216 328 197) (point 138465 308 36) (point 349585 324 89) (point 245945 855 1094) (point 245964 855 1113) (point 245951 855 1100) (point 245952 855 1101) (point 349215 797 579) (point 349211 797 578) (point 349220 753 350) (point 349213 838 237) (point 349222 753 351);
 Row (point 245972 855 1121) (point 348813 838 406) (point 348808 753 354) (point 389957 12 399) (point 348807 328 201) (point 138850 308 37) (point 349148 324 90) (point 245970 855 1119) (point 245989 855 1138) (point 245976 855 1125) (point 245977 855 1126) (point 348806 797 575) (point 348802 797 574) (point 348810 753 355) (point 348804 838 235) (point 348812 753 356);
 Row (point 245997 855 1146) (point 348397 838 404) (point 348392 753 359) (point 389757 12 199) (point 348391 328 205) (point 139285 308 38) (point 348736 324 91) (point 245995 855 1144) (point 246014 855 1163) (point 246001 855 1150) (point 246002 855 1151) (point 348390 797 573) (point 348385 797 572) (point 348394 753 360) (point 348388 838 233) (point 348396 753 361);
 Row (point 246022 855 1171) (point 347997 838 402) (point 347992 753 364) (point 389578 12 20) (point 347991 328 209) (point 139721 308 39) (point 348328 324 92) (point 246020 855 1169) (point 246039 855 1188) (point 246026 855 1175) (point 246027 855 1176) (point 347990 797 571) (point 347986 797 570) (point 347994 753 365) (point 347988 838 231) (point 347996 753 366);
 Row (point 246047 855 1196) (point 347554 838 400) (point 347548 753 369) (point 389368 11 2118) (point 347547 328 213) (point 140120 308 40) (point 347924 324 93) (point 246045 855 1194) (point 246064 855 1213) (point 246051 855 1200) (point 246052 855 1201) (point 347546 797 569) (point 347540 797 568) (point 347550 753 370) (point 347544 838 229) (point 347553 753 371);
 Row (point 246072 855 1221) (point 347098 838 398) (point 347092 753 374) (point 389159 11 1909) (point 347091 328 217) (point 140510 308 41) (point 347469 324 94) (point 246070 855 1219) (point 246089 855 1238) (point 246076 855 1225) (point 246077 855 1226) (point 347090 797 567) (point 347085 797 566) (point 347095 753 375) (point 347088 838 227) (point 347097 753 376);
 Row (point 246097 855 1246) (point 346652 838 396) (point 346647 753 379) (point 388968 11 1718) (point 346646 328 221) (point 140908 308 42) (point 347020 324 95) (point 246095 855 1244) (point 246114 855 1263) (point 246101 855 1250) (point 246102 855 1251) (point 346645 797 565) (point 346641 797 564) (point 346649 753 380) (point 346643 838 225) (point 346651 753 381);
 Row (point 246122 855 1271) (point 346193 838 394) (point 346187 753 384) (point 388769 11 1519) (point 346186 328 225) (point 141290 308 43) (point 346577 324 96) (point 246120 855 1269) (point 246139 855 1288) (point 246126 855 1275) (point 246127 855 1276) (point 346185 797 563) (point 346181 797 562) (point 346190 753 385) (point 346183 838 223) (point 346192 753 386);
 Row (point 246147 855 1296) (point 345745 838 392) (point 345739 753 389) (point 388590 11 1340) (point 345738 328 229) (point 141719 308 44) (point 346112 324 97) (point 246145 855 1294) (point 246164 855 1313) (point 246151 855 1300) (point 246152 855 1301) (point 345737 797 561) (point 345733 797 560) (point 345741 753 390) (point 345735 838 221) (point 345744 753 391);
 Row (point 246197 855 1346) (point 345285 838 388) (point 345279 753 394) (point 388413 11 1163) (point 345278 328 233) (point 142156 308 45) (point 345663 324 98) (point 246195 855 1344) (point 246214 855 1363) (point 246201 855 1350) (point 246202 855 1351) (point 345277 797 559) (point 345273 797 558) (point 345281 753 395) (point 345275 838 217) (point 345283 753 396);
 Row (point 246222 855 1371) (point 344856 838 386) (point 344851 753 399) (point 388235 11 985) (point 344850 328 237) (point 142563 308 46) (point 345216 324 99) (point 246220 855 1369) (point 246239 855 1388) (point 246226 855 1375) (point 246227 855 1376) (point 344849 797 557) (point 344844 797 556) (point 344853 753 400) (point 344846 838 215) (point 344855 753 401);
 Row (point 246247 855 1396) (point 344440 838 384) (point 344434 753 404) (point 388046 11 796) (point 344433 328 241) (point 142953 308 47) (point 344772 324 100) (point 246245 855 1394) (point 246264 855 1413) (point 246251 855 1400) (point 246252 855 1401) (point 344432 797 553) (point 344428 797 552) (point 344436 753 405) (point 344430 838 213) (point 344438 753 406);
 Row (point 246272 855 1421) (point 344006 838 382) (point 344000 753 409) (point 387842 11 592) (point 343999 328 245) (point 143353 308 48) (point 344364 324 101) (point 246270 855 1419) (point 246289 855 1438) (point 246276 855 1425) (point 246277 855 1426) (point 343998 797 551) (point 343994 797 550) (point 344002 753 410) (point 343996 838 211) (point 344005 753 411);
 Row (point 246297 855 1446) (point 343607 838 380) (point 343601 753 414) (point 387661 11 411) (point 343600 328 249) (point 143743 308 49) (point 343936 324 102) (point 246295 855 1444) (point 246314 855 1463) (point 246301 855 1450) (point 246302 855 1451) (point 343599 797 549) (point 343594 797 548) (point 343603 753 415) (point 343597 838 209) (point 343606 753 416);
 Row (point 246322 855 1471) (point 343164 838 378) (point 343159 753 419) (point 387446 11 196) (point 343158 328 253) (point 144154 308 50) (point 343529 324 103) (point 246320 855 1469) (point 246339 855 1488) (point 246326 855 1475) (point 246327 855 1476) (point 343157 797 547) (point 343153 797 546) (point 343161 753 420) (point 343155 838 207) (point 343163 753 421);
 Row (point 246347 855 1496) (point 342731 838 376) (point 342726 753 424) (point 387237 10 2151) (point 342725 328 257) (point 144591 308 51) (point 343083 324 104) (point 246345 855 1494) (point 246364 855 1513) (point 246351 855 1500) (point 246352 855 1501) (point 342724 797 545) (point 342720 797 544) (point 342728 753 425) (point 342722 838 205) (point 342730 753 426);
 Row (point 246372 855 1521) (point 342302 838 374) (point 342297 753 429) (point 387038 10 1952) (point 342296 328 261) (point 145009 308 52) (point 342655 324 105) (point 246370 855 1519) (point 246389 855 1538) (point 246376 855 1525) (point 246377 855 1526) (point 342295 797 543) (point 342290 797 542) (point 342299 753 430) (point 342293 838 203) (point 342301 753 431);
 Row (point 246397 855 1546) (point 341849 838 372) (point 341843 753 434) (point 386837 10 1751) (point 341842 328 265) (point 145403 308 53) (point 342221 324 106) (point 246395 855 1544) (point 246414 855 1563) (point 246401 855 1550) (point 246402 855 1551) (point 341841 797 541) (point 341836 797 540) (point 341845 753 435) (point 341838 838 201) (point 341847 753 436);
 Row (point 246422 855 1571) (point 341401 838 370) (point 341396 753 439) (point 386657 10 1571) (point 341395 328 269) (point 145795 308 54) (point 341768 324 107) (point 246420 855 1569) (point 246439 855 1588) (point 246426 855 1575) (point 246427 855 1576) (point 341393 797 539) (point 341389 797 538) (point 341398 753 440) (point 341391 838 199) (point 341400 753 441);
 Row (point 246472 855 1621) (point 340579 838 366) (point 340521 753 444) (point 386185 10 1099) (point 340509 328 273) (point 146192 308 55) (point 341325 324 108) (point 246470 855 1619) (point 246489 855 1638) (point 246476 855 1625) (point 246477 855 1626) (point 340500 797 537) (point 340451 797 536) (point 340542 753 445) (point 340476 838 195) (point 340563 753 446);
 Row (point 246497 855 1646) (point 335258 838 364) (point 335222 753 449) (point 383536 9 672) (point 335221 328 277) (point 146591 308 56) (point 339753 324 109) (point 246495 855 1644) (point 246514 856 4) (point 246501 855 1650) (point 246502 855 1651) (point 335217 797 535) (point 335196 797 534) (point 335235 753 450) (point 335209 838 193) (point 335250 753 451);
 Row (point 246522 856 12) (point 330759 838 362) (point 330705 753 454) (point 381835 8 1239) (point 330694 328 281) (point 147027 308 57) (point 334614 324 110) (point 246520 856 10) (point 246539 856 29) (point 246526 856 16) (point 246527 856 17) (point 330687 797 527) (point 330637 797 526) (point 330724 753 455) (point 330659 838 191) (point 330744 753 456);
 Row (point 246547 856 37) (point 325053 838 356) (point 325002 753 459) (point 379965 7 1619) (point 324992 328 285) (point 147460 308 58) (point 329913 324 111) (point 246545 856 35) (point 246564 856 54) (point 246551 856 41) (point 246552 856 42) (point 324984 797 523) (point 324944 797 522) (point 325020 753 460) (point 324963 838 185) (point 325038 753 461);
 Row (point 246572 856 62) (point 319525 838 352) (point 319474 753 464) (point 378355 7 9) (point 319463 328 289) (point 147855 308 59) (point 324307 324 112) (point 246570 856 60) (point 246589 856 79) (point 246576 856 66) (point 246577 856 67) (point 319454 797 521) (point 319410 797 520) (point 319492 753 465) (point 319432 838 181) (point 319510 753 466);
 Row (point 246597 856 87) (point 313856 838 350) (point 313802 753 469) (point 376643 6 585) (point 313791 328 293) (point 148240 308 60) (point 318722 324 113) (point 246595 856 85) (point 246614 856 104) (point 246601 856 91) (point 246602 856 92) (point 313783 797 519) (point 313739 797 518) (point 313821 753 470) (point 313761 838 179) (point 313841 753 471);
 Row (point 246622 856 112) (point 308118 838 348) (point 308065 753 474) (point 374917 5 1148) (point 308053 328 297) (point 148643 308 61) (point 313054 324 114) (point 246620 856 110) (point 246639 856 129) (point 246626 856 116) (point 246627 856 117) (point 308044 797 517) (point 307999 797 516) (point 308084 753 475) (point 308021 838 177) (point 308103 753 476);
 Row (point 246647 856 137) (point 302675 838 346) (point 302624 753 479) (point 373284 4 1803) (point 302613 328 301) (point 149026 308 62) (point 307372 324 115) (point 246645 856 135) (point 246664 856 154) (point 246651 856 141) (point 246652 856 142) (point 302605 797 515) (point 302561 797 514) (point 302642 753 480) (point 302583 838 175) (point 302661 753 481);
 Row (point 246672 856 162) (point 297272 838 344) (point 297219 753 484) (point 371658 4 177) (point 297208 328 305) (point 149462 308 63) (point 301928 324 116) (point 246670 856 160) (point 246689 856 179) (point 246676 856 166) (point 246677 856 167) (point 297201 797 513) (point 297155 797 512) (point 297238 753 485) (point 297178 838 173) (point 297257 753 486);
 Row (point 246697 856 187) (point 291941 838 342) (point 291888 753 489) (point 371076 3 1904) (point 291877 328 309) (point 149896 308 64) (point 296523 324 117) (point 246695 856 185) (point 246714 856 204) (point 246701 856 191) (point 246702 856 192) (point 291869 797 511) (point 291825 797 510) (point 291908 753 490) (point 291847 838 171) (point 291926 753 491);
 Row (point 246747 856 237) (point 286494 838 338) (point 286441 753 494) (point 369843 3 671) (point 286430 328 313) (point 150302 308 65) (point 291198 324 118) (point 246745 856 235) (point 246764 856 254) (point 246751 856 241) (point 246752 856 242) (point 286423 797 509) (point 286379 797 508) (point 286460 753 495) (point 286401 838 167) (point 286479 753 496);
 Row (point 246772 856 262) (point 281705 838 336) (point 281675 753 499) (point 367594 2 721) (point 281671 328 317) (point 150682 308 66) (point 285739 324 119) (point 246770 856 260) (point 246789 856 279) (point 246776 856 266) (point 246777 856 267) (point 281666 797 507) (point 281642 797 506) (point 281687 753 500) (point 281653 838 165) (point 281698 753 501);
 Row (point 246797 856 287) (point 278874 838 334) (point 278864 753 504) (point 367050 2 177) (point 278863 328 321) (point 151082 308 67) (point 281085 324 120) (point 246795 856 285) (point 246814 856 304) (point 246801 856 291) (point 246802 856 292) (point 278862 797 503) (point 278858 797 502) (point 278866 753 505) (point 278860 838 163) (point 278868 753 506);
 Row (point 246822 856 312) (point 273599 838 332) (point 273548 753 509) (point 365904 1 1300) (point 273537 328 325) (point 151467 308 68) (point 278307 324 121) (point 246820 856 310) (point 246839 856 329) (point 246826 856 316) (point 246827 856 317) (point 273529 797 501) (point 273486 797 500) (point 273567 753 510) (point 273508 838 161) (point 273585 753 511);
 Row (point 246847 856 337) (point 359336 838 330) (point 359290 753 514) (point 394622 14 449) (point 359283 328 329) (point 151903 308 69) (point 272946 324 122) (point 246845 856 335) (point 246864 856 354) (point 246851 856 341) (point 246852 856 342) (point 359282 797 499) (point 359269 797 498) (point 359309 753 515) (point 359280 838 159) (point 359324 753 516);
 Row (point 246872 856 362) (point 355024 839 1) (point 354979 753 519) (point 392632 13 767) (point 354960 328 333) (point 152340 308 70) (point 358795 324 123) (point 246870 856 360) (point 246889 856 379) (point 246876 856 366) (point 246877 856 367) (point 354951 797 623) (point 354903 797 622) (point 354994 753 520) (point 354925 838 289) (point 355008 753 521);
 Row (point 246897 856 387) (point 350594 838 434) (point 350537 753 524) (point 390675 12 1117) (point 350526 328 337) (point 152742 308 71) (point 354361 324 124) (point 246895 856 385) (point 246914 856 404) (point 246901 856 391) (point 246902 856 392) (point 350518 797 599) (point 350473 797 598) (point 350556 753 525) (point 350496 838 263) (point 350577 753 526);
 Row (point 246922 856 412) (point 346172 838 412) (point 346121 754 2) (point 388763 11 1513) (point 346109 328 341) (point 153140 308 72) (point 349950 324 125) (point 246920 856 410) (point 246939 856 429) (point 246926 856 416) (point 246927 856 417) (point 346102 797 577) (point 346064 797 576) (point 346139 754 3) (point 346074 838 241) (point 346158 754 4);
 Row (point 246947 856 437) (point 341753 838 390) (point 341711 754 7) (point 386825 10 1739) (point 341699 328 345) (point 153540 308 73) (point 345550 324 126) (point 246945 856 435) (point 246964 856 454) (point 246951 856 441) (point 246952 856 442) (point 341692 797 555) (point 341661 797 554) (point 341721 754 8) (point 341674 838 219) (point 341735 754 9);
 Row (point 246972 856 462) (point 297121 838 368) (point 296598 754 12) (point 371492 4 11) (point 296486 328 349) (point 153935 308 74) (point 341187 324 127) (point 246970 856 460) (point 246989 856 479) (point 246976 856 466) (point 246977 856 467) (point 296411 797 533) (point 295972 797 532) (point 296786 754 13) (point 296181 838 197) (point 296973 754 14);
 Row (point 247022 856 512) (point 341655 838 340) (point 341228 754 17) (point 386629 10 1543) (point 341174 328 353) (point 154342 308 75) (point 289865 324 128) (point 247020 856 510) (point 247039 856 529) (point 247026 856 516) (point 247027 856 517) (point 341100 797 505) (point 337254 797 504) (point 341367 754 18) (point 339353 838 169) (point 341559 754 19);
 Row (point 247047 856 537) (point 334966 838 354) (point 334961 754 22) (point 383396 9 532) (point 334960 328 357) (point 154748 308 76) (point 279317 324 129) (point 247045 856 535) (point 247064 856 554) (point 247051 856 541) (point 247052 856 542) (point 334959 797 531) (point 334954 797 530) (point 334963 754 23) (point 334956 838 183) (point 334965 754 24);
 Row (point 247072 856 562) (point 334512 838 360) (point 334507 754 27) (point 383214 9 350) (point 334505 328 361) (point 155150 308 77) (point 334890 324 130) (point 247070 856 560) (point 247089 856 579) (point 247076 856 566) (point 247077 856 567) (point 334504 797 529) (point 334500 797 528) (point 334509 754 28) (point 334502 838 189) (point 334511 754 29);
 Row (point 247097 856 587) (point 333598 838 358) (point 333591 754 32) (point 382871 9 7) (point 333589 328 365) (point 155606 308 78) (point 334432 324 131) (point 247095 856 585) (point 247114 856 604) (point 247101 856 591) (point 247102 856 592) (point 333588 797 525) (point 333584 797 524) (point 333593 754 33) (point 333586 838 187) (point 333597 754 34)].
Definition route q := nth (Z.to_nat q) rows (Row (point 0 0 0) (point 0 0 0) (point 0 0 0) (point 0 0 0) (point 0 0 0) (point 0 0 0) (point 0 0 0) (point 0 0 0) (point 0 0 0) (point 0 0 0) (point 0 0 0) (point 0 0 0) (point 0 0 0) (point 0 0 0) (point 0 0 0) (point 0 0 0) ).

(* Each selected page is decoded at most once per certificate. Uncached
   pages retain the original lookup, so the table is exact everywhere. *)
Definition mask := List.repeat false 308 ++ [true] ++ List.repeat false 15 ++ [true] ++ List.repeat false 3 ++ [true] ++ List.repeat false 424 ++ [true] ++ [true] ++ List.repeat false 42 ++ [true] ++ List.repeat false 40 ++ [true] ++ [true] ++ List.repeat false 15 ++ [true] ++ [true].
Fixpoint memo (keys:list bool) (ps:list PrimString.string) :=
 match keys,ps with
 | b::ks,p::qs => (if b then Some (RV.decode p) else None)::memo ks qs
 | _,_ => []
 end.
Definition fetch xs ps p n :=
 match nth_error xs p with
 | Some (Some (Some es)) => nth_error es n
 | Some (Some None) => None
 | _ => row_at ps p n end.
Definition cache := fetch (memo mask cells) cells.
Lemma cache_ok m ps p n : fetch (memo m ps) ps p n = row_at ps p n.
Proof.
 unfold fetch. revert ps p. induction m as [|b m IH];intros [|x ps] [|p];cbn [nth_error memo];try reflexivity.
 - destruct b;[|reflexivity]. unfold row_at. cbn [nth_error]. now destruct (RV.decode x).
 - exact (IH ps p).
Qed.
Lemma cached p n : cache p n = row_at cells p n.
Proof. apply cache_ok. Qed.
Definition incoming_ag t := join 75 65 (slice (ag t) 65 8 10)
 (join 65 33 (slice (ag t) 65 18 32) (RV.lit 33 0)).
Definition previous t := join 75 68 (ref (dest t))
 (join 68 33 (join 35 32 (ref (func t)) (ref (va t))) (join 33 32 (ref (pav t)) (ref (pa t)))).
Definition merged_ag t := join 117 41 (join 76 34 (slice (gate t) 75 33 42) (ref (extra t)))
 (join 41 39 (join 2 1 (ref (misc t)) (ref (lr t))) (join 39 7 (ref (result_d t)) (ref (snap t)))).
Definition test f q :=
 let t := route q in let a := alloc (LdOwnerPins.route q) in
 member f (accept t) 1 /\ member f (ag t) 65 /\ member f (dest t) 7 /\ member f (va t) 32 /\
 member f (pav t) 1 /\ member f (pa t) 32 /\ member f (func t) 3 /\
 member f (extra t) 34 /\ member f (misc t) 1 /\ member f (lr t) 1 /\
 member f (result_d t) 32 /\ member f (snap t) 7 /\ member f (gate t) 75 /\ member f (all_d t) 117 /\
 id (func t) = ff q 4 /\
 route_eq f (accept_d t) 75 (VExprCond (ref (accept t)) (incoming_ag t) (previous t)) /\
 route_eq f (gate t) 75 (VExprCond (ref a) (ref (unused t)) (ref (accept_d t))) /\
 route_eq f (all_d t) 117 (VExprCond (ref a) (RV.lit 117 0) (merged_ag t)) /\
 f (pg (func t)) (ix (func t)) = Some (RV.Eqn (id (func t)) 3 true None (RV.resize 3 (slice (all_d t) 117 107 3))).
Lemma transport f g q : (forall p n, f p n = g p n) -> test f q -> test g q.
Proof. intros E T. unfold test,member,route_eq in T |- *. repeat rewrite E in T. exact T. Qed.
Definition testb f q :=
 let t := route q in let a := alloc (LdOwnerPins.route q) in
 widthb f (accept t) 1 && widthb f (ag t) 65 && widthb f (dest t) 7 && widthb f (va t) 32 &&
 widthb f (pav t) 1 && widthb f (pa t) 32 && widthb f (func t) 3 &&
 widthb f (extra t) 34 && widthb f (misc t) 1 && widthb f (lr t) 1 &&
 widthb f (result_d t) 32 && widthb f (snap t) 7 && widthb f (gate t) 75 && widthb f (all_d t) 117 &&
 (id (func t) =? ff q 4) &&
 routeb f (accept_d t) 75 (VExprCond (ref (accept t)) (incoming_ag t) (previous t)) &&
 routeb f (gate t) 75 (VExprCond (ref a) (ref (unused t)) (ref (accept_d t))) &&
 routeb f (all_d t) 117 (VExprCond (ref a) (RV.lit 117 0) (merged_ag t)) &&
 lineb f (func t) 3 true (slice (all_d t) 117 107 3).
Lemma test_ok f q : testb f q = true -> test f q.
Proof.
 unfold testb,test.
 intros T. repeat match goal with K : _ && _ = true |- _ => apply andb_true_iff in K; destruct K end.
 repeat first [apply conj|apply member_ok;assumption|apply route_ok;assumption|
               apply line_ok;assumption|apply Z.eqb_eq;assumption].
Qed.
Lemma checked : forallb (fun n => testb cache (Z.of_nat n)) (seq 0 64) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma valid q : 0<=q<64 -> test (row_at cells) q.
Proof.
 intro B. pose proof (proj1 (forallb_forall _ _) checked (Z.to_nat q)
    (proj2 (in_seq 64 0 (Z.to_nat q)) ltac:(lia))) as T. cbv beta in T. rewrite Z2Nat.id in T by lia.
 exact (transport _ _ _ cached (test_ok _ _ T)).
Qed.


Definition input_test q := let p := unused (route q) in
 row_at inputs (pg p) (ix p) = Some (RV.Eqn (id p) 75 false None (RV.resize 75 (RV.lit 1 0))).
Definition inp_cache :=
 let xs := List.map RV.decode inputs in fun p n =>
 match nth_error xs p with Some (Some es) => nth_error es n | _ => None end.
Lemma inp_cached p n : inp_cache p n = row_at inputs p n.
Proof.
 unfold inp_cache,row_at. rewrite nth_error_map.
 destruct (nth_error inputs p);reflexivity.
Qed.
Definition unusedb q := lineb inp_cache (unused (route q)) 75 false (RV.lit 1 0).
Lemma inputs_checked : forallb (fun n => unusedb (Z.of_nat n)) (seq 0 64) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma input_ok q : 0<=q<64 -> input_test q.
Proof.
 intro B. pose proof (proj1 (forallb_forall _ _) inputs_checked (Z.to_nat q)
    (proj2 (in_seq 64 0 (Z.to_nat q)) ltac:(lia))) as T. cbv beta in T. rewrite Z2Nat.id in T by lia.
 unfold input_test. rewrite <- inp_cached. apply line_ok. exact T.
Qed.
End ExLoadAgPins.
