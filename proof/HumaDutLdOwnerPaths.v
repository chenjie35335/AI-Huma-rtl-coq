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
Module LdOwnerPaths.
Record lane := Lane { en:pin; meta:pin; br:pin; waitbit:pin }.
Record branch := Branch { res:pin; gate:pin }.
Definition P k p n := Pin k (Z.to_nat p) (Z.to_nat n).
Definition lanes := [
 Lane (P 225454 460 141) (P 225485 650 989) (P 225469 475 338) (P 96449 744 401);
 Lane (P 225412 460 139) (P 225444 650 988) (P 225428 475 337) (P 96446 744 336);
 Lane (P 225371 460 137) (P 225403 650 987) (P 225387 475 336) (P 96444 744 271);
 Lane (P 225330 460 135) (P 225361 650 986) (P 225346 475 335) (P 96442 744 206);
 Lane (P 225288 460 133) (P 225320 650 985) (P 225304 475 334) (P 96440 744 141);
 Lane (P 225246 460 131) (P 225278 650 984) (P 225262 475 333) (P 96437 744 76);
 Lane (P 225205 460 129) (P 225237 650 983) (P 225220 475 332) (P 96435 744 11);
 Lane (P 225163 460 127) (P 225195 650 982) (P 225179 475 331) (P 96433 743 1130)].
Definition paths := [
 [(Branch (P 358782 767 792) (P 129654 744 402));
  (Branch (P 358783 766 521) (P 129651 744 337));
  (Branch (P 358785 765 747) (P 129649 744 272));
  (Branch (P 358786 765 119) (P 129647 744 207));
  (Branch (P 358787 763 100) (P 129644 744 142));
  (Branch (P 358788 756 192) (P 129642 744 77));
  (Branch (P 358789 753 178) (P 129640 744 12));
  (Branch (P 358790 745 128) (P 129638 743 1131))];
 [(Branch (P 358339 767 793) (P 130076 744 403));
  (Branch (P 358340 766 522) (P 130074 744 338));
  (Branch (P 358341 765 748) (P 130071 744 273));
  (Branch (P 358342 765 120) (P 130069 744 208));
  (Branch (P 358344 763 101) (P 130067 744 143));
  (Branch (P 358345 756 193) (P 130065 744 78));
  (Branch (P 358346 753 179) (P 130063 744 13));
  (Branch (P 358347 745 129) (P 130061 743 1132))];
 [(Branch (P 357902 767 794) (P 130486 744 404));
  (Branch (P 357903 766 523) (P 130484 744 339));
  (Branch (P 357904 765 749) (P 130482 744 274));
  (Branch (P 357905 765 121) (P 130479 744 209));
  (Branch (P 357906 763 102) (P 130477 744 144));
  (Branch (P 357907 756 194) (P 130475 744 79));
  (Branch (P 357908 753 180) (P 130472 744 14));
  (Branch (P 357909 745 130) (P 130470 743 1133))];
 [(Branch (P 357486 767 795) (P 130901 744 405));
  (Branch (P 357487 766 524) (P 130898 744 340));
  (Branch (P 357488 765 750) (P 130896 744 275));
  (Branch (P 357489 765 122) (P 130894 744 210));
  (Branch (P 357491 763 103) (P 130891 744 145));
  (Branch (P 357492 756 195) (P 130889 744 80));
  (Branch (P 357493 753 181) (P 130887 744 15));
  (Branch (P 357494 745 131) (P 130883 743 1134))];
 [(Branch (P 357061 767 796) (P 131306 744 406));
  (Branch (P 357062 766 525) (P 131304 744 341));
  (Branch (P 357063 765 751) (P 131302 744 276));
  (Branch (P 357064 765 123) (P 131300 744 211));
  (Branch (P 357065 763 104) (P 131298 744 146));
  (Branch (P 357066 756 196) (P 131296 744 81));
  (Branch (P 357068 753 182) (P 131294 744 16));
  (Branch (P 357069 745 132) (P 131292 743 1135))];
 [(Branch (P 356643 767 797) (P 131691 744 407));
  (Branch (P 356644 766 526) (P 131689 744 342));
  (Branch (P 356645 765 752) (P 131687 744 277));
  (Branch (P 356646 765 124) (P 131684 744 212));
  (Branch (P 356647 763 105) (P 131682 744 147));
  (Branch (P 356649 756 197) (P 131680 744 82));
  (Branch (P 356650 753 183) (P 131677 744 17));
  (Branch (P 356651 745 133) (P 131675 743 1136))];
 [(Branch (P 356186 767 798) (P 132126 744 408));
  (Branch (P 356187 766 527) (P 132124 744 343));
  (Branch (P 356188 765 753) (P 132122 744 278));
  (Branch (P 356189 765 125) (P 132120 744 213));
  (Branch (P 356190 763 106) (P 132117 744 148));
  (Branch (P 356191 756 198) (P 132115 744 83));
  (Branch (P 356192 753 184) (P 132113 744 18));
  (Branch (P 356193 745 134) (P 132111 743 1137))];
 [(Branch (P 355737 767 799) (P 132516 744 409));
  (Branch (P 355738 766 528) (P 132514 744 344));
  (Branch (P 355740 765 754) (P 132512 744 279));
  (Branch (P 355741 765 126) (P 132510 744 214));
  (Branch (P 355742 763 107) (P 132508 744 149));
  (Branch (P 355743 756 199) (P 132506 744 84));
  (Branch (P 355744 753 185) (P 132504 744 19));
  (Branch (P 355745 745 135) (P 132502 743 1138))];
 [(Branch (P 355286 767 800) (P 132878 744 410));
  (Branch (P 355287 766 529) (P 132876 744 345));
  (Branch (P 355288 765 755) (P 132873 744 280));
  (Branch (P 355289 765 127) (P 132871 744 215));
  (Branch (P 355291 763 108) (P 132869 744 150));
  (Branch (P 355292 756 200) (P 132867 744 85));
  (Branch (P 355293 753 186) (P 132865 744 20));
  (Branch (P 355294 745 136) (P 132863 743 1139))];
 [(Branch (P 354831 767 801) (P 133274 744 411));
  (Branch (P 354832 766 530) (P 133272 744 346));
  (Branch (P 354833 765 756) (P 133270 744 281));
  (Branch (P 354834 765 128) (P 133268 744 216));
  (Branch (P 354835 763 109) (P 133266 744 151));
  (Branch (P 354836 756 201) (P 133264 744 86));
  (Branch (P 354837 753 187) (P 133262 744 21));
  (Branch (P 354838 745 137) (P 133260 743 1140))];
 [(Branch (P 354382 767 802) (P 133664 744 412));
  (Branch (P 354383 766 531) (P 133662 744 347));
  (Branch (P 354384 765 757) (P 133660 744 282));
  (Branch (P 354385 765 129) (P 133658 744 217));
  (Branch (P 354386 763 110) (P 133656 744 152));
  (Branch (P 354387 756 202) (P 133654 744 87));
  (Branch (P 354388 753 188) (P 133652 744 22));
  (Branch (P 354390 745 138) (P 133650 743 1141))];
 [(Branch (P 353967 767 803) (P 134081 744 413));
  (Branch (P 353968 766 532) (P 134079 744 348));
  (Branch (P 353969 765 758) (P 134076 744 283));
  (Branch (P 353970 765 130) (P 134074 744 218));
  (Branch (P 353971 763 111) (P 134072 744 153));
  (Branch (P 353972 756 203) (P 134069 744 88));
  (Branch (P 353973 753 189) (P 134067 744 23));
  (Branch (P 353974 745 139) (P 134065 743 1142))];
 [(Branch (P 353528 767 804) (P 134517 744 414));
  (Branch (P 353529 766 533) (P 134515 744 349));
  (Branch (P 353531 765 759) (P 134513 744 284));
  (Branch (P 353532 765 131) (P 134510 744 219));
  (Branch (P 353533 763 112) (P 134508 744 154));
  (Branch (P 353534 756 204) (P 134506 744 89));
  (Branch (P 353535 753 190) (P 134503 744 24));
  (Branch (P 353536 745 140) (P 134501 743 1143))];
 [(Branch (P 353124 767 805) (P 134930 744 415));
  (Branch (P 353126 766 534) (P 134928 744 350));
  (Branch (P 353127 765 760) (P 134926 744 285));
  (Branch (P 353128 765 132) (P 134924 744 220));
  (Branch (P 353129 763 113) (P 134922 744 155));
  (Branch (P 353130 756 205) (P 134920 744 90));
  (Branch (P 353131 753 191) (P 134918 744 25));
  (Branch (P 353133 745 141) (P 134916 743 1144))];
 [(Branch (P 352692 767 806) (P 135325 744 416));
  (Branch (P 352693 766 535) (P 135323 744 351));
  (Branch (P 352694 765 761) (P 135321 744 286));
  (Branch (P 352695 765 133) (P 135319 744 221));
  (Branch (P 352696 763 114) (P 135317 744 156));
  (Branch (P 352697 756 206) (P 135314 744 91));
  (Branch (P 352698 753 192) (P 135312 744 26));
  (Branch (P 352699 745 142) (P 135310 743 1145))];
 [(Branch (P 352274 767 807) (P 135721 744 417));
  (Branch (P 352275 766 536) (P 135719 744 352));
  (Branch (P 352276 765 762) (P 135717 744 287));
  (Branch (P 352277 765 134) (P 135714 744 222));
  (Branch (P 352279 763 115) (P 135712 744 157));
  (Branch (P 352280 756 207) (P 135710 744 92));
  (Branch (P 352281 753 193) (P 135708 744 27));
  (Branch (P 352282 745 143) (P 135706 743 1146))];
 [(Branch (P 351823 767 808) (P 136117 744 418));
  (Branch (P 351824 766 537) (P 136115 744 353));
  (Branch (P 351825 765 763) (P 136113 744 288));
  (Branch (P 351827 765 135) (P 136111 744 223));
  (Branch (P 351828 763 116) (P 136109 744 158));
  (Branch (P 351829 756 208) (P 136107 744 93));
  (Branch (P 351830 753 194) (P 136105 744 28));
  (Branch (P 351831 745 144) (P 136102 743 1147))];
 [(Branch (P 351373 767 809) (P 136517 744 419));
  (Branch (P 351374 766 538) (P 136513 744 354));
  (Branch (P 351375 765 764) (P 136511 744 289));
  (Branch (P 351377 765 136) (P 136509 744 224));
  (Branch (P 351378 763 117) (P 136507 744 159));
  (Branch (P 351379 756 209) (P 136504 744 94));
  (Branch (P 351380 753 195) (P 136502 744 29));
  (Branch (P 351381 745 145) (P 136500 743 1148))];
 [(Branch (P 350928 767 810) (P 136953 744 420));
  (Branch (P 350929 766 539) (P 136951 744 355));
  (Branch (P 350931 765 765) (P 136948 744 290));
  (Branch (P 350932 765 137) (P 136946 744 225));
  (Branch (P 350933 763 118) (P 136944 744 160));
  (Branch (P 350934 756 210) (P 136942 744 95));
  (Branch (P 350935 753 196) (P 136939 744 30));
  (Branch (P 350936 745 146) (P 136937 743 1149))];
 [(Branch (P 350468 767 811) (P 137383 744 421));
  (Branch (P 350469 766 540) (P 137381 744 356));
  (Branch (P 350470 765 766) (P 137379 744 291));
  (Branch (P 350471 765 138) (P 137377 744 226));
  (Branch (P 350472 763 119) (P 137375 744 161));
  (Branch (P 350474 756 211) (P 137373 744 96));
  (Branch (P 350475 753 197) (P 137371 744 31));
  (Branch (P 350476 745 147) (P 137369 743 1150))];
 [(Branch (P 350019 767 812) (P 137777 744 422));
  (Branch (P 350020 766 541) (P 137775 744 357));
  (Branch (P 350021 765 767) (P 137773 744 292));
  (Branch (P 350022 765 139) (P 137771 744 227));
  (Branch (P 350023 763 120) (P 137769 744 162));
  (Branch (P 350025 756 212) (P 137767 744 97));
  (Branch (P 350026 753 198) (P 137765 744 32));
  (Branch (P 350027 745 148) (P 137763 743 1151))];
 [(Branch (P 349577 767 813) (P 138163 744 423));
  (Branch (P 349578 766 542) (P 138161 744 358));
  (Branch (P 349579 765 768) (P 138158 744 293));
  (Branch (P 349580 765 140) (P 138156 744 228));
  (Branch (P 349581 763 121) (P 138154 744 163));
  (Branch (P 349582 756 213) (P 138152 744 98));
  (Branch (P 349583 753 199) (P 138150 744 33));
  (Branch (P 349584 745 149) (P 138148 743 1152))];
 [(Branch (P 349140 767 814) (P 138564 744 424));
  (Branch (P 349141 766 543) (P 138562 744 359));
  (Branch (P 349142 765 769) (P 138560 744 294));
  (Branch (P 349143 765 141) (P 138558 744 229));
  (Branch (P 349144 763 122) (P 138556 744 164));
  (Branch (P 349145 756 214) (P 138554 744 99));
  (Branch (P 349146 753 200) (P 138552 744 34));
  (Branch (P 349147 745 150) (P 138550 743 1153))];
 [(Branch (P 348727 767 815) (P 138952 744 425));
  (Branch (P 348729 766 544) (P 138949 744 360));
  (Branch (P 348730 765 770) (P 138947 744 295));
  (Branch (P 348731 765 142) (P 138945 744 230));
  (Branch (P 348732 763 123) (P 138942 744 165));
  (Branch (P 348733 756 215) (P 138940 744 100));
  (Branch (P 348734 753 201) (P 138938 744 35));
  (Branch (P 348735 745 151) (P 138935 743 1154))];
 [(Branch (P 348320 767 816) (P 139388 744 426));
  (Branch (P 348321 766 545) (P 139386 744 361));
  (Branch (P 348322 765 771) (P 139383 744 296));
  (Branch (P 348323 765 143) (P 139381 744 231));
  (Branch (P 348324 763 124) (P 139379 744 166));
  (Branch (P 348325 756 216) (P 139376 744 101));
  (Branch (P 348326 753 202) (P 139374 744 36));
  (Branch (P 348327 745 152) (P 139372 743 1155))];
 [(Branch (P 347915 767 817) (P 139822 744 427));
  (Branch (P 347916 766 546) (P 139820 744 362));
  (Branch (P 347917 765 772) (P 139818 744 297));
  (Branch (P 347918 765 144) (P 139814 744 232));
  (Branch (P 347920 763 125) (P 139812 744 167));
  (Branch (P 347921 756 217) (P 139810 744 102));
  (Branch (P 347922 753 203) (P 139807 744 37));
  (Branch (P 347923 745 153) (P 139805 743 1156))];
 [(Branch (P 347460 767 818) (P 140228 744 428));
  (Branch (P 347461 766 547) (P 140226 744 363));
  (Branch (P 347462 765 773) (P 140224 744 298));
  (Branch (P 347463 765 145) (P 140222 744 233));
  (Branch (P 347465 763 126) (P 140219 744 168));
  (Branch (P 347466 756 218) (P 140217 744 103));
  (Branch (P 347467 753 204) (P 140215 744 38));
  (Branch (P 347468 745 154) (P 140212 743 1157))];
 [(Branch (P 347011 767 819) (P 140608 744 429));
  (Branch (P 347012 766 548) (P 140605 744 364));
  (Branch (P 347013 765 774) (P 140603 744 299));
  (Branch (P 347014 765 146) (P 140601 744 234));
  (Branch (P 347015 763 127) (P 140599 744 169));
  (Branch (P 347016 756 219) (P 140597 744 104));
  (Branch (P 347017 753 205) (P 140595 744 39));
  (Branch (P 347019 745 155) (P 140593 743 1158))];
 [(Branch (P 346568 767 820) (P 141006 744 430));
  (Branch (P 346569 766 549) (P 141004 744 365));
  (Branch (P 346571 765 775) (P 141001 744 300));
  (Branch (P 346572 765 147) (P 140999 744 235));
  (Branch (P 346573 763 128) (P 140997 744 170));
  (Branch (P 346574 756 220) (P 140995 744 105));
  (Branch (P 346575 753 206) (P 140992 744 40));
  (Branch (P 346576 745 156) (P 140990 743 1159))];
 [(Branch (P 346103 767 821) (P 141392 744 431));
  (Branch (P 346104 766 550) (P 141390 744 366));
  (Branch (P 346105 765 776) (P 141388 744 301));
  (Branch (P 346106 765 148) (P 141385 744 236));
  (Branch (P 346107 763 129) (P 141383 744 171));
  (Branch (P 346108 756 221) (P 141381 744 106));
  (Branch (P 346110 753 207) (P 141379 744 41));
  (Branch (P 346111 745 157) (P 141376 743 1160))];
 [(Branch (P 345655 767 822) (P 141830 744 432));
  (Branch (P 345656 766 551) (P 141827 744 367));
  (Branch (P 345657 765 777) (P 141825 744 302));
  (Branch (P 345658 765 149) (P 141823 744 237));
  (Branch (P 345659 763 130) (P 141820 744 172));
  (Branch (P 345660 756 222) (P 141818 744 107));
  (Branch (P 345661 753 208) (P 141816 744 42));
  (Branch (P 345662 745 158) (P 141814 743 1161))];
 [(Branch (P 345207 767 823) (P 142266 744 433));
  (Branch (P 345208 766 552) (P 142264 744 368));
  (Branch (P 345209 765 778) (P 142261 744 303));
  (Branch (P 345210 765 150) (P 142259 744 238));
  (Branch (P 345212 763 131) (P 142257 744 173));
  (Branch (P 345213 756 223) (P 142254 744 108));
  (Branch (P 345214 753 209) (P 142252 744 43));
  (Branch (P 345215 745 159) (P 142250 743 1162))];
 [(Branch (P 344763 767 824) (P 142663 744 434));
  (Branch (P 344764 766 553) (P 142661 744 369));
  (Branch (P 344765 765 779) (P 142659 744 304));
  (Branch (P 344766 765 151) (P 142656 744 239));
  (Branch (P 344768 763 132) (P 142654 744 174));
  (Branch (P 344769 756 224) (P 142652 744 109));
  (Branch (P 344770 753 210) (P 142649 744 44));
  (Branch (P 344771 745 160) (P 142647 743 1163))];
 [(Branch (P 344355 767 825) (P 143050 744 435));
  (Branch (P 344356 766 554) (P 143047 744 370));
  (Branch (P 344357 765 780) (P 143045 744 305));
  (Branch (P 344359 765 152) (P 143043 744 240));
  (Branch (P 344360 763 133) (P 143041 744 175));
  (Branch (P 344361 756 225) (P 143039 744 110));
  (Branch (P 344362 753 211) (P 143037 744 45));
  (Branch (P 344363 745 161) (P 143034 743 1164))];
 [(Branch (P 343928 767 826) (P 143449 744 436));
  (Branch (P 343929 766 555) (P 143447 744 371));
  (Branch (P 343930 765 781) (P 143444 744 306));
  (Branch (P 343931 765 153) (P 143442 744 241));
  (Branch (P 343932 763 134) (P 143440 744 176));
  (Branch (P 343933 756 226) (P 143437 744 111));
  (Branch (P 343934 753 212) (P 143435 744 46));
  (Branch (P 343935 745 162) (P 143433 743 1165))];
 [(Branch (P 343519 767 827) (P 143832 744 437));
  (Branch (P 343521 766 556) (P 143830 744 372));
  (Branch (P 343522 765 782) (P 143828 744 307));
  (Branch (P 343523 765 154) (P 143825 744 242));
  (Branch (P 343524 763 135) (P 143823 744 177));
  (Branch (P 343525 756 227) (P 143821 744 112));
  (Branch (P 343526 753 213) (P 143819 744 47));
  (Branch (P 343527 745 163) (P 143817 743 1166))];
 [(Branch (P 343074 767 828) (P 144263 744 438));
  (Branch (P 343075 766 557) (P 144261 744 373));
  (Branch (P 343076 765 783) (P 144259 744 308));
  (Branch (P 343077 765 155) (P 144257 744 243));
  (Branch (P 343079 763 136) (P 144254 744 178));
  (Branch (P 343080 756 228) (P 144252 744 113));
  (Branch (P 343081 753 214) (P 144250 744 48));
  (Branch (P 343082 745 164) (P 144247 743 1167))];
 [(Branch (P 342647 767 829) (P 144701 744 439));
  (Branch (P 342648 766 558) (P 144698 744 374));
  (Branch (P 342649 765 784) (P 144696 744 309));
  (Branch (P 342650 765 156) (P 144694 744 244));
  (Branch (P 342651 763 137) (P 144692 744 179));
  (Branch (P 342652 756 229) (P 144689 744 114));
  (Branch (P 342653 753 215) (P 144687 744 49));
  (Branch (P 342654 745 165) (P 144685 743 1168))];
 [(Branch (P 342212 767 830) (P 145107 744 440));
  (Branch (P 342213 766 559) (P 145105 744 375));
  (Branch (P 342214 765 785) (P 145103 744 310));
  (Branch (P 342216 765 157) (P 145101 744 245));
  (Branch (P 342217 763 138) (P 145099 744 180));
  (Branch (P 342218 756 230) (P 145097 744 115));
  (Branch (P 342219 753 216) (P 145095 744 50));
  (Branch (P 342220 745 166) (P 145093 743 1169))];
 [(Branch (P 341760 767 831) (P 145494 744 441));
  (Branch (P 341761 766 560) (P 145492 744 376));
  (Branch (P 341762 765 786) (P 145490 744 311));
  (Branch (P 341763 765 158) (P 145488 744 246));
  (Branch (P 341764 763 139) (P 145486 744 181));
  (Branch (P 341765 756 231) (P 145484 744 116));
  (Branch (P 341766 753 217) (P 145482 744 51));
  (Branch (P 341767 745 167) (P 145479 743 1170))];
 [(Branch (P 341317 767 832) (P 145891 744 442));
  (Branch (P 341318 766 561) (P 145888 744 377));
  (Branch (P 341319 765 787) (P 145886 744 312));
  (Branch (P 341320 765 159) (P 145884 744 247));
  (Branch (P 341321 763 140) (P 145882 744 182));
  (Branch (P 341322 756 232) (P 145880 744 117));
  (Branch (P 341323 753 218) (P 145878 744 52));
  (Branch (P 341324 745 168) (P 145876 743 1171))];
 [(Branch (P 339654 767 833) (P 146278 744 443));
  (Branch (P 339667 766 562) (P 146276 744 378));
  (Branch (P 339679 765 788) (P 146274 744 313));
  (Branch (P 339691 765 160) (P 146272 744 248));
  (Branch (P 339703 763 141) (P 146270 744 183));
  (Branch (P 339716 756 233) (P 146268 744 118));
  (Branch (P 339729 753 219) (P 146266 744 53));
  (Branch (P 339741 745 169) (P 146264 743 1172))];
 [(Branch (P 334516 767 834) (P 146700 744 444));
  (Branch (P 334528 766 563) (P 146698 744 379));
  (Branch (P 334548 765 789) (P 146696 744 314));
  (Branch (P 334559 765 161) (P 146693 744 249));
  (Branch (P 334570 763 142) (P 146691 744 184));
  (Branch (P 334582 756 234) (P 146689 744 119));
  (Branch (P 334594 753 220) (P 146686 744 54));
  (Branch (P 334605 745 170) (P 146684 743 1173))];
 [(Branch (P 329824 767 835) (P 147137 744 445));
  (Branch (P 329835 766 564) (P 147134 744 380));
  (Branch (P 329845 765 790) (P 147132 744 315));
  (Branch (P 329856 765 162) (P 147130 744 250));
  (Branch (P 329865 763 143) (P 147127 744 185));
  (Branch (P 329875 756 235) (P 147125 744 120));
  (Branch (P 329887 753 221) (P 147123 744 55));
  (Branch (P 329900 745 171) (P 147120 743 1174))];
 [(Branch (P 324223 767 836) (P 147544 744 446));
  (Branch (P 324230 766 565) (P 147542 744 381));
  (Branch (P 324240 765 791) (P 147540 744 316));
  (Branch (P 324251 765 163) (P 147538 744 251));
  (Branch (P 324262 763 144) (P 147536 744 186));
  (Branch (P 324274 756 236) (P 147534 744 121));
  (Branch (P 324285 753 222) (P 147532 744 56));
  (Branch (P 324296 745 172) (P 147530 743 1175))];
 [(Branch (P 318634 767 837) (P 147938 744 447));
  (Branch (P 318645 766 566) (P 147936 744 382));
  (Branch (P 318656 765 792) (P 147934 744 317));
  (Branch (P 318667 765 164) (P 147932 744 252));
  (Branch (P 318678 763 145) (P 147930 744 187));
  (Branch (P 318689 756 237) (P 147928 744 122));
  (Branch (P 318700 753 223) (P 147926 744 57));
  (Branch (P 318711 745 173) (P 147924 743 1176))];
 [(Branch (P 312962 767 838) (P 148337 744 448));
  (Branch (P 312973 766 567) (P 148335 744 383));
  (Branch (P 312985 765 793) (P 148333 744 318));
  (Branch (P 312998 765 165) (P 148331 744 253));
  (Branch (P 313009 763 146) (P 148329 744 188));
  (Branch (P 313020 756 238) (P 148327 744 123));
  (Branch (P 313032 753 224) (P 148325 744 58));
  (Branch (P 313043 745 174) (P 148322 743 1177))];
 [(Branch (P 307283 767 839) (P 148729 744 449));
  (Branch (P 307294 766 568) (P 148727 744 384));
  (Branch (P 307305 765 794) (P 148725 744 319));
  (Branch (P 307316 765 166) (P 148723 744 254));
  (Branch (P 307328 763 147) (P 148721 744 189));
  (Branch (P 307339 756 239) (P 148719 744 124));
  (Branch (P 307350 753 225) (P 148717 744 59));
  (Branch (P 307361 745 175) (P 148715 743 1178))];
 [(Branch (P 301836 767 840) (P 149135 744 450));
  (Branch (P 301847 766 569) (P 149133 744 385));
  (Branch (P 301859 765 795) (P 149130 744 320));
  (Branch (P 301870 765 167) (P 149128 744 255));
  (Branch (P 301881 763 148) (P 149126 744 190));
  (Branch (P 301894 756 240) (P 149124 744 125));
  (Branch (P 301906 753 226) (P 149121 744 60));
  (Branch (P 301917 745 176) (P 149119 743 1179))];
 [(Branch (P 296434 767 841) (P 149572 744 451));
  (Branch (P 296445 766 570) (P 149570 744 386));
  (Branch (P 296456 765 796) (P 149568 744 321));
  (Branch (P 296467 765 168) (P 149565 744 256));
  (Branch (P 296478 763 149) (P 149563 744 191));
  (Branch (P 296490 756 241) (P 149561 744 126));
  (Branch (P 296501 753 227) (P 149559 744 61));
  (Branch (P 296512 745 177) (P 149555 743 1180))];
 [(Branch (P 291109 767 842) (P 149997 744 452));
  (Branch (P 291121 766 571) (P 149995 744 387));
  (Branch (P 291132 765 797) (P 149993 744 322));
  (Branch (P 291143 765 169) (P 149991 744 257));
  (Branch (P 291154 763 150) (P 149989 744 192));
  (Branch (P 291165 756 242) (P 149987 744 127));
  (Branch (P 291176 753 228) (P 149985 744 62));
  (Branch (P 291187 745 178) (P 149983 743 1181))];
 [(Branch (P 285649 767 843) (P 150389 744 453));
  (Branch (P 285660 766 572) (P 150387 744 388));
  (Branch (P 285671 765 798) (P 150385 744 323));
  (Branch (P 285682 765 170) (P 150383 744 258));
  (Branch (P 285695 763 151) (P 150381 744 193));
  (Branch (P 285706 756 243) (P 150379 744 128));
  (Branch (P 285717 753 229) (P 150377 744 63));
  (Branch (P 285728 745 179) (P 150375 743 1182))];
 [(Branch (P 281071 767 844) (P 150779 744 454));
  (Branch (P 281072 766 573) (P 150777 744 389));
  (Branch (P 281073 765 799) (P 150775 744 324));
  (Branch (P 281074 765 171) (P 150773 744 259));
  (Branch (P 281075 763 152) (P 150771 744 194));
  (Branch (P 281076 756 244) (P 150769 744 129));
  (Branch (P 281077 753 230) (P 150766 744 64));
  (Branch (P 281079 745 180) (P 150764 743 1183))];
 [(Branch (P 278218 767 845) (P 151179 744 455));
  (Branch (P 278229 766 574) (P 151177 744 390));
  (Branch (P 278240 765 800) (P 151175 744 325));
  (Branch (P 278251 765 172) (P 151173 744 260));
  (Branch (P 278262 763 153) (P 151171 744 195));
  (Branch (P 278273 756 245) (P 151169 744 130));
  (Branch (P 278284 753 231) (P 151167 744 65));
  (Branch (P 278296 745 181) (P 151165 744 0))];
 [(Branch (P 272862 767 846) (P 151571 744 456));
  (Branch (P 272872 766 575) (P 151569 744 391));
  (Branch (P 272883 765 801) (P 151566 744 326));
  (Branch (P 272893 765 173) (P 151564 744 261));
  (Branch (P 272904 763 154) (P 151562 744 196));
  (Branch (P 272914 756 246) (P 151559 744 131));
  (Branch (P 272925 753 232) (P 151557 744 66));
  (Branch (P 272936 745 182) (P 151555 744 1))];
 [(Branch (P 358714 767 847) (P 152005 744 457));
  (Branch (P 358725 766 576) (P 152003 744 392));
  (Branch (P 358737 765 802) (P 152001 744 327));
  (Branch (P 358743 765 174) (P 151998 744 262));
  (Branch (P 358744 763 155) (P 151996 744 197));
  (Branch (P 358755 756 247) (P 151994 744 132));
  (Branch (P 358769 753 233) (P 151991 744 67));
  (Branch (P 358784 745 183) (P 151989 744 2))];
 [(Branch (P 354294 767 848) (P 152443 744 458));
  (Branch (P 354301 766 577) (P 152441 744 393));
  (Branch (P 354312 765 803) (P 152439 744 328));
  (Branch (P 354322 765 175) (P 152437 744 263));
  (Branch (P 354330 763 156) (P 152434 744 198));
  (Branch (P 354341 756 248) (P 152432 744 133));
  (Branch (P 354348 753 234) (P 152430 744 68));
  (Branch (P 354349 745 184) (P 152427 744 3))];
 [(Branch (P 349905 767 849) (P 152845 744 459));
  (Branch (P 349911 766 578) (P 152843 744 394));
  (Branch (P 349913 765 804) (P 152841 744 329));
  (Branch (P 349914 765 176) (P 152839 744 264));
  (Branch (P 349915 763 157) (P 152837 744 199));
  (Branch (P 349922 756 249) (P 152835 744 134));
  (Branch (P 349933 753 235) (P 152833 744 69));
  (Branch (P 349942 745 185) (P 152831 744 4))];
 [(Branch (P 345507 767 850) (P 153239 744 460));
  (Branch (P 345508 766 579) (P 153237 744 395));
  (Branch (P 345513 765 805) (P 153235 744 330));
  (Branch (P 345518 765 177) (P 153233 744 265));
  (Branch (P 345533 763 158) (P 153231 744 200));
  (Branch (P 345542 756 250) (P 153229 744 135));
  (Branch (P 345548 753 236) (P 153227 744 70));
  (Branch (P 345549 745 186) (P 153225 744 5))];
 [(Branch (P 341124 767 851) (P 153634 744 461));
  (Branch (P 341134 766 580) (P 153632 744 396));
  (Branch (P 341144 765 806) (P 153630 744 331));
  (Branch (P 341159 765 178) (P 153627 744 266));
  (Branch (P 341168 763 159) (P 153625 744 201));
  (Branch (P 341178 756 251) (P 153623 744 136));
  (Branch (P 341185 753 237) (P 153621 744 71));
  (Branch (P 341186 745 187) (P 153619 744 6))];
 [(Branch (P 289022 767 852) (P 154038 744 462));
  (Branch (P 289124 766 581) (P 154035 744 397));
  (Branch (P 289225 765 807) (P 154033 744 332));
  (Branch (P 289329 765 179) (P 154031 744 267));
  (Branch (P 289433 763 160) (P 154027 744 202));
  (Branch (P 289543 756 252) (P 154025 744 137));
  (Branch (P 289654 753 238) (P 154023 744 72));
  (Branch (P 289762 745 188) (P 154021 744 7))];
 [(Branch (P 361519 767 853) (P 154441 744 463));
  (Branch (P 271900 766 582) (P 154439 744 398));
  (Branch (P 272929 765 808) (P 154436 744 333));
  (Branch (P 273954 765 180) (P 154434 744 268));
  (Branch (P 275055 763 161) (P 154432 744 203));
  (Branch (P 276135 756 253) (P 154430 744 138));
  (Branch (P 277292 753 239) (P 154428 744 73));
  (Branch (P 278403 745 189) (P 154426 744 8))];
 [(Branch (P 334882 767 854) (P 154850 744 464));
  (Branch (P 334883 766 583) (P 154848 744 399));
  (Branch (P 334884 765 809) (P 154846 744 334));
  (Branch (P 334885 765 181) (P 154844 744 269));
  (Branch (P 334886 763 162) (P 154842 744 204));
  (Branch (P 334887 756 254) (P 154840 744 139));
  (Branch (P 334888 753 240) (P 154838 744 74));
  (Branch (P 334889 745 190) (P 154836 744 9))];
 [(Branch (P 334424 767 855) (P 155263 744 465));
  (Branch (P 334425 766 584) (P 155260 744 400));
  (Branch (P 334426 765 810) (P 155258 744 335));
  (Branch (P 334427 765 182) (P 155256 744 270));
  (Branch (P 334428 763 163) (P 155253 744 205));
  (Branch (P 334429 756 255) (P 155251 744 140));
  (Branch (P 334430 753 241) (P 155249 744 75));
  (Branch (P 334431 745 191) (P 155247 744 10))]].
Definition path q := List.combine (nth (Z.to_nat q) paths []) lanes.
Definition stack r :=
 join 54 53 (ref (en r))
  (join 53 7 (join 46 32 (slice (meta r) 20 6 14) (ref (br r)))
   (join 7 1 (slice (meta r) 20 0 6) (ref (waitbit r)))).
Definition valid r := at_pin (en r) 1 /\ at_pin (meta r) 20 /\ at_pin (br r) 32 /\ at_pin (waitbit r) 1.
Lemma sources : Forall valid lanes.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat constructor|]);constructor. Qed.
Definition table :=
 let b743 := StqPack.bank 743 in let b744 := StqPack.bank 744 in let b745 := StqPack.bank 745 in
 let b753 := StqPack.bank 753 in let b756 := StqPack.bank 756 in let b763 := StqPack.bank 763 in
 let b765 := StqPack.bank 765 in let b766 := StqPack.bank 766 in let b767 := StqPack.bank 767 in
 fun p n => nth_error (
 if Z.of_nat p =? 743 then b743 else if Z.of_nat p =? 744 then b744 else
 if Z.of_nat p =? 745 then b745 else if Z.of_nat p =? 753 then b753 else
 if Z.of_nat p =? 756 then b756 else if Z.of_nat p =? 763 then b763 else
 if Z.of_nat p =? 765 then b765 else if Z.of_nat p =? 766 then b766 else
 if Z.of_nat p =? 767 then b767 else StqPack.bank p) n.
Lemma cached p n : table p n = row_at cells p n.
Proof.
  unfold table. enough (forall p, nth_error (StqPack.bank p) n = row_at cells p n) as T.
  { repeat match goal with
    | |- context[if Z.of_nat p =? ?k then _ else _] =>
      destruct (Z.of_nat p =? k) eqn:?; [replace p with (Z.to_nat k) by
        (match goal with E : (Z.of_nat p =? k) = true |- _ => apply Z.eqb_eq in E;rewrite <- E,Nat2Z.id;reflexivity end);apply T|]
    end. apply T. }
  clear p. intro p. unfold StqPack.bank,row_at. destruct (nth_error cells p) as [s|];[destruct (RV.decode s)|];
    try reflexivity;destruct n;reflexivity.
Qed.
Definition target (xs:list (branch*lane)) :=
 match xs with [] => RV.lit 54 0 | (x,_)::_ => ref (res x) end.
Definition muxed f x r xs :=
 match f (pg (res x)) (ix (res x)) with
 | Some (RV.Eqn k w false None (VExprBinOp VBinBAnd (VExprCast m (VExprCond a b d)) z)) =>
   (k =? id (res x)) && (w =? 54) && same m (RV.num 54) && same a (ref (gate x)) &&
   same b (stack r) && same d (target xs) && same z (RV.lit 54 (2^54-1))
 | _ => false end.
Fixpoint audit f xs := match xs with
 | [] => true
 | (x,r)::tl => seen f (gate x) (id (gate x)) 1 && muxed f x r tl && audit f tl end.
Definition merged_expr (xs:list (branch*lane)) := Select.tree_of 1 (map (fun p => ref (gate (fst p))) xs).
Definition firing f p xs :=
 match f (pg p) (ix p) with
 | Some (RV.Eqn k w false None (VExprBinOp VBinBAnd (VExprCast m (VExprUniOp VUniOr a)) z)) =>
   (k =? id p) && (w =? 1) && same m (RV.num 1) && same a (merged_expr xs) && same z (RV.lit 1 1)
 | _ => false end.
Definition verify f q :=
 let xs := path q in
 same (ref (payload (route q))) (target xs) && firing f (alloc (route q)) xs &&
 Nat.eqb (List.length xs) 8 && audit f xs.
Lemma checked : (let f:=table in forallb (fun n => verify f (Z.of_nat n)) (seq 0 64)) = true.
Proof. vm_compute;reflexivity. Qed.
Lemma verified q : 0<=q<64 -> verify table q = true.
Proof.
 intro B. pose proof checked as X. cbv zeta in X. rewrite forallb_forall in X.
 specialize (X (Z.to_nat q) ltac:(apply in_seq;lia)). now rewrite Z2Nat.id in X by lia.
Qed.
End LdOwnerPaths.
