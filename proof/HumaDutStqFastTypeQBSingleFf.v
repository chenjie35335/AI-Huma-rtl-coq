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
From Huma Require Import HumaDutStqFastTypeAmoCond HumaDutStqFastTypeAmoWire.
From Huma Require Import HumaDutResultCheck.
Module StqFastTypeQBSingleFf.
Import ReadZero GprPermitFast WbRobMask StqFastTypeQBSingleReady NpcDeepIqStage.
Record row := Row {keep:link; kept:link; add:link; open_:link; pass:link; allow:link; accepted:link; reset:link}.
Definition ps:=[288;511;513;621;624;766;767;768]%nat.
Local Definition pin_at (k pg i:Z) := ReadZero.L k (Z.to_nat pg) (Z.to_nat i).
Definition rows:=[Row (pin_at 27571 511 854) (pin_at 27572 513 987) (pin_at 27573 621 1009) (pin_at 53168 288 67) (pin_at 27574 624 210) (pin_at 27575 766 409) (pin_at 27576 767 680) (pin_at 348290 768 372);
Row (pin_at 27627 511 855) (pin_at 27628 513 988) (pin_at 27629 621 1010) (pin_at 53168 288 67) (pin_at 27630 624 211) (pin_at 27631 766 410) (pin_at 27633 767 681) (pin_at 348279 768 373);
Row (pin_at 27685 511 856) (pin_at 27686 513 989) (pin_at 27687 621 1011) (pin_at 53168 288 67) (pin_at 27688 624 212) (pin_at 27689 766 411) (pin_at 27690 767 682) (pin_at 348063 768 374);
Row (pin_at 27742 511 857) (pin_at 27743 513 990) (pin_at 27744 621 1012) (pin_at 53168 288 67) (pin_at 27745 624 213) (pin_at 27746 766 412) (pin_at 27747 767 683) (pin_at 348008 768 375);
Row (pin_at 27798 511 858) (pin_at 27799 513 991) (pin_at 27800 621 1013) (pin_at 53168 288 67) (pin_at 27801 624 214) (pin_at 27802 766 413) (pin_at 27803 767 684) (pin_at 347914 768 376);
Row (pin_at 27855 511 859) (pin_at 27856 513 992) (pin_at 27857 621 1014) (pin_at 53168 288 67) (pin_at 27858 624 215) (pin_at 27859 766 414) (pin_at 27860 767 685) (pin_at 347876 768 377);
Row (pin_at 27912 511 860) (pin_at 27913 513 993) (pin_at 27914 621 1015) (pin_at 53168 288 67) (pin_at 27915 624 216) (pin_at 27916 766 415) (pin_at 27917 767 686) (pin_at 347866 768 378);
Row (pin_at 27969 511 861) (pin_at 27970 513 994) (pin_at 27971 621 1016) (pin_at 53168 288 67) (pin_at 27972 624 217) (pin_at 27973 766 416) (pin_at 27974 767 687) (pin_at 347678 768 379);
Row (pin_at 28025 511 862) (pin_at 28026 513 995) (pin_at 28027 621 1017) (pin_at 53168 288 67) (pin_at 28029 624 218) (pin_at 28030 766 417) (pin_at 28031 767 688) (pin_at 347565 768 380);
Row (pin_at 28082 511 863) (pin_at 28083 513 996) (pin_at 28084 621 1018) (pin_at 53168 288 67) (pin_at 28085 624 219) (pin_at 28086 766 418) (pin_at 28087 767 689) (pin_at 347478 768 381);
Row (pin_at 28138 511 864) (pin_at 28139 513 997) (pin_at 28140 621 1019) (pin_at 53168 288 67) (pin_at 28141 624 220) (pin_at 28142 766 419) (pin_at 28143 767 690) (pin_at 347430 768 382);
Row (pin_at 28194 511 865) (pin_at 28195 513 998) (pin_at 28196 621 1020) (pin_at 53168 288 67) (pin_at 28197 624 221) (pin_at 28198 766 420) (pin_at 28200 767 691) (pin_at 347418 768 383);
Row (pin_at 28251 511 866) (pin_at 28252 513 999) (pin_at 28253 621 1021) (pin_at 53168 288 67) (pin_at 28254 624 222) (pin_at 28255 766 421) (pin_at 28256 767 692) (pin_at 347397 768 384);
Row (pin_at 28307 511 867) (pin_at 28308 513 1000) (pin_at 28309 621 1022) (pin_at 53168 288 67) (pin_at 28310 624 223) (pin_at 28311 766 422) (pin_at 28312 767 693) (pin_at 347159 768 385);
Row (pin_at 28364 511 868) (pin_at 28365 513 1001) (pin_at 28366 621 1023) (pin_at 53168 288 67) (pin_at 28367 624 224) (pin_at 28368 766 423) (pin_at 28369 767 694) (pin_at 347083 768 386);
Row (pin_at 28422 511 869) (pin_at 28423 513 1002) (pin_at 28424 621 1024) (pin_at 53168 288 67) (pin_at 28425 624 225) (pin_at 28426 766 424) (pin_at 28427 767 695) (pin_at 346996 768 387);
Row (pin_at 28479 511 870) (pin_at 28480 513 1003) (pin_at 28481 621 1025) (pin_at 53168 288 67) (pin_at 28482 624 226) (pin_at 28483 766 425) (pin_at 28484 767 696) (pin_at 346973 768 388);
Row (pin_at 28536 511 871) (pin_at 28537 513 1004) (pin_at 28538 621 1026) (pin_at 53168 288 67) (pin_at 28539 624 227) (pin_at 28540 766 426) (pin_at 28541 767 697) (pin_at 346960 768 389);
Row (pin_at 28594 511 872) (pin_at 28595 513 1005) (pin_at 28596 621 1027) (pin_at 53168 288 67) (pin_at 28597 624 228) (pin_at 28598 766 427) (pin_at 28599 767 698) (pin_at 346720 768 390);
Row (pin_at 28653 511 873) (pin_at 28654 513 1006) (pin_at 28655 621 1028) (pin_at 53168 288 67) (pin_at 28656 624 229) (pin_at 28657 766 428) (pin_at 28658 767 699) (pin_at 346663 768 391);
Row (pin_at 28712 511 874) (pin_at 28713 513 1007) (pin_at 28714 621 1029) (pin_at 53168 288 67) (pin_at 28715 624 230) (pin_at 28716 766 429) (pin_at 28717 767 700) (pin_at 346567 768 392);
Row (pin_at 28770 511 875) (pin_at 28771 513 1008) (pin_at 28772 621 1030) (pin_at 53168 288 67) (pin_at 28773 624 231) (pin_at 28774 766 430) (pin_at 28775 767 701) (pin_at 346529 768 393);
Row (pin_at 28828 511 876) (pin_at 28829 513 1009) (pin_at 28830 621 1031) (pin_at 53168 288 67) (pin_at 28831 624 232) (pin_at 28832 766 431) (pin_at 28833 767 702) (pin_at 346520 768 394);
Row (pin_at 28887 511 877) (pin_at 28888 513 1010) (pin_at 28889 621 1032) (pin_at 53168 288 67) (pin_at 28890 624 233) (pin_at 28891 766 432) (pin_at 28892 767 703) (pin_at 346321 768 395);
Row (pin_at 28945 511 878) (pin_at 28946 513 1011) (pin_at 28947 621 1033) (pin_at 53168 288 67) (pin_at 28948 624 234) (pin_at 28949 766 433) (pin_at 28950 767 704) (pin_at 346205 768 396);
Row (pin_at 29001 511 879) (pin_at 29002 513 1012) (pin_at 29003 621 1034) (pin_at 53168 288 67) (pin_at 29004 624 235) (pin_at 29005 766 434) (pin_at 29006 767 705) (pin_at 346120 768 397);
Row (pin_at 29057 511 880) (pin_at 29059 513 1013) (pin_at 29060 621 1035) (pin_at 53168 288 67) (pin_at 29061 624 236) (pin_at 29062 766 435) (pin_at 29063 767 706) (pin_at 346073 768 398);
Row (pin_at 29115 511 881) (pin_at 29116 513 1014) (pin_at 29117 621 1036) (pin_at 53168 288 67) (pin_at 29118 624 237) (pin_at 29119 766 436) (pin_at 29120 767 707) (pin_at 346063 768 399);
Row (pin_at 29172 511 882) (pin_at 29173 513 1015) (pin_at 29174 621 1037) (pin_at 53168 288 67) (pin_at 29175 624 238) (pin_at 29176 766 437) (pin_at 29177 767 708) (pin_at 346042 768 400);
Row (pin_at 29228 511 883) (pin_at 29229 513 1016) (pin_at 29230 621 1038) (pin_at 53168 288 67) (pin_at 29232 624 239) (pin_at 29233 766 438) (pin_at 29234 767 709) (pin_at 345805 768 401);
Row (pin_at 29285 511 884) (pin_at 29286 513 1017) (pin_at 29287 621 1039) (pin_at 53168 288 67) (pin_at 29288 624 240) (pin_at 29289 766 439) (pin_at 29290 767 710) (pin_at 345730 768 402);
Row (pin_at 29342 511 885) (pin_at 29343 513 1018) (pin_at 29344 621 1040) (pin_at 53168 288 67) (pin_at 29345 624 241) (pin_at 29346 766 440) (pin_at 29347 767 711) (pin_at 345640 768 403);
Row (pin_at 29399 511 886) (pin_at 29400 513 1019) (pin_at 29401 621 1041) (pin_at 53168 288 67) (pin_at 29402 624 242) (pin_at 29403 766 441) (pin_at 29404 767 712) (pin_at 345616 768 404);
Row (pin_at 29456 511 887) (pin_at 29457 513 1020) (pin_at 29458 621 1042) (pin_at 53168 288 67) (pin_at 29459 624 243) (pin_at 29460 766 442) (pin_at 29461 767 713) (pin_at 345603 768 405);
Row (pin_at 29512 511 888) (pin_at 29513 513 1021) (pin_at 29514 621 1043) (pin_at 53168 288 67) (pin_at 29515 624 244) (pin_at 29516 766 443) (pin_at 29517 767 714) (pin_at 345353 768 406);
Row (pin_at 29569 511 889) (pin_at 29570 513 1022) (pin_at 29571 621 1044) (pin_at 53168 288 67) (pin_at 29572 624 245) (pin_at 29573 766 444) (pin_at 29574 767 715) (pin_at 345297 768 407);
Row (pin_at 29626 511 890) (pin_at 29628 513 1023) (pin_at 29629 621 1045) (pin_at 53168 288 67) (pin_at 29630 624 246) (pin_at 29631 766 445) (pin_at 29632 767 716) (pin_at 345206 768 408);
Row (pin_at 29683 511 891) (pin_at 29684 513 1024) (pin_at 29685 621 1046) (pin_at 53168 288 67) (pin_at 29686 624 247) (pin_at 29687 766 446) (pin_at 29688 767 717) (pin_at 345172 768 409);
Row (pin_at 29739 511 892) (pin_at 29740 513 1025) (pin_at 29741 621 1047) (pin_at 53168 288 67) (pin_at 29742 624 248) (pin_at 29743 766 447) (pin_at 29744 767 718) (pin_at 345165 768 410);
Row (pin_at 29796 511 893) (pin_at 29797 513 1026) (pin_at 29798 621 1048) (pin_at 53168 288 67) (pin_at 29800 624 249) (pin_at 29801 766 448) (pin_at 29802 767 719) (pin_at 344981 768 411);
Row (pin_at 29854 511 894) (pin_at 29855 513 1027) (pin_at 29856 621 1049) (pin_at 53168 288 67) (pin_at 29857 624 250) (pin_at 29858 766 449) (pin_at 29859 767 720) (pin_at 344867 768 412);
Row (pin_at 29910 511 895) (pin_at 29911 513 1028) (pin_at 29912 621 1050) (pin_at 53168 288 67) (pin_at 29913 624 251) (pin_at 29914 766 450) (pin_at 29915 767 721) (pin_at 344783 768 413);
Row (pin_at 29966 511 896) (pin_at 29967 513 1029) (pin_at 29968 621 1051) (pin_at 53168 288 67) (pin_at 29969 624 252) (pin_at 29970 766 451) (pin_at 29971 767 722) (pin_at 344732 768 414);
Row (pin_at 30023 511 897) (pin_at 30024 513 1030) (pin_at 30025 621 1052) (pin_at 53168 288 67) (pin_at 30026 624 253) (pin_at 30027 766 452) (pin_at 30028 767 723) (pin_at 344723 768 415);
Row (pin_at 30080 511 898) (pin_at 30081 513 1031) (pin_at 30082 621 1053) (pin_at 53168 288 67) (pin_at 30083 624 254) (pin_at 30084 766 453) (pin_at 30085 767 724) (pin_at 344707 768 416);
Row (pin_at 30138 511 899) (pin_at 30139 513 1032) (pin_at 30140 621 1054) (pin_at 53168 288 67) (pin_at 30141 624 255) (pin_at 30142 766 454) (pin_at 30143 767 725) (pin_at 344495 768 417);
Row (pin_at 30195 511 900) (pin_at 30197 513 1033) (pin_at 30198 621 1055) (pin_at 53168 288 67) (pin_at 30199 624 256) (pin_at 30200 766 455) (pin_at 30201 767 726) (pin_at 344426 768 418);
Row (pin_at 30254 511 901) (pin_at 30255 513 1034) (pin_at 30257 621 1056) (pin_at 53168 288 67) (pin_at 30258 624 257) (pin_at 30259 766 456) (pin_at 30260 767 727) (pin_at 344340 768 419);
Row (pin_at 30313 511 902) (pin_at 30314 513 1035) (pin_at 30315 621 1057) (pin_at 53168 288 67) (pin_at 30317 624 258) (pin_at 30318 766 457) (pin_at 30319 767 728) (pin_at 344319 768 420);
Row (pin_at 30372 511 903) (pin_at 30373 513 1036) (pin_at 30374 621 1058) (pin_at 53168 288 67) (pin_at 30376 624 259) (pin_at 30377 766 458) (pin_at 30378 767 729) (pin_at 344306 768 421);
Row (pin_at 30430 511 904) (pin_at 30431 513 1037) (pin_at 30432 621 1059) (pin_at 53168 288 67) (pin_at 30433 624 260) (pin_at 30435 766 459) (pin_at 30436 767 730) (pin_at 344071 768 422);
Row (pin_at 30488 511 905) (pin_at 30489 513 1038) (pin_at 30490 621 1060) (pin_at 53168 288 67) (pin_at 30491 624 261) (pin_at 30492 766 460) (pin_at 30493 767 731) (pin_at 344017 768 423);
Row (pin_at 30545 511 906) (pin_at 30546 513 1039) (pin_at 30547 621 1061) (pin_at 53168 288 67) (pin_at 30548 624 262) (pin_at 30549 766 461) (pin_at 30550 767 732) (pin_at 343927 768 424);
Row (pin_at 30603 511 907) (pin_at 30604 513 1040) (pin_at 30605 621 1062) (pin_at 53168 288 67) (pin_at 30606 624 263) (pin_at 30607 766 462) (pin_at 30608 767 733) (pin_at 343893 768 425);
Row (pin_at 30659 511 908) (pin_at 30660 513 1041) (pin_at 30661 621 1063) (pin_at 53168 288 67) (pin_at 30662 624 264) (pin_at 30663 766 463) (pin_at 30664 767 734) (pin_at 343886 768 426);
Row (pin_at 30715 511 909) (pin_at 30716 513 1042) (pin_at 30717 621 1064) (pin_at 53168 288 67) (pin_at 30718 624 265) (pin_at 30719 766 464) (pin_at 30720 767 735) (pin_at 343731 768 427);
Row (pin_at 30772 511 910) (pin_at 30774 513 1043) (pin_at 30775 621 1065) (pin_at 53168 288 67) (pin_at 30776 624 266) (pin_at 30777 766 465) (pin_at 30778 767 736) (pin_at 343619 768 428);
Row (pin_at 30830 511 911) (pin_at 30831 513 1044) (pin_at 30832 621 1066) (pin_at 53168 288 67) (pin_at 30833 624 267) (pin_at 30834 766 466) (pin_at 30835 767 737) (pin_at 343537 768 429);
Row (pin_at 30886 511 912) (pin_at 30887 513 1045) (pin_at 30888 621 1067) (pin_at 53168 288 67) (pin_at 30889 624 268) (pin_at 30890 766 467) (pin_at 30891 767 738) (pin_at 343490 768 430);
Row (pin_at 30942 511 913) (pin_at 30943 513 1046) (pin_at 30944 621 1068) (pin_at 53168 288 67) (pin_at 30946 624 269) (pin_at 30947 766 468) (pin_at 30948 767 739) (pin_at 343478 768 431);
Row (pin_at 31000 511 914) (pin_at 31001 513 1047) (pin_at 31002 621 1069) (pin_at 53168 288 67) (pin_at 31003 624 270) (pin_at 31004 766 469) (pin_at 31005 767 740) (pin_at 343463 768 432);
Row (pin_at 31057 511 915) (pin_at 31058 513 1048) (pin_at 31059 621 1070) (pin_at 53168 288 67) (pin_at 31060 624 271) (pin_at 31061 766 470) (pin_at 31062 767 741) (pin_at 343224 768 433);
Row (pin_at 31113 511 916) (pin_at 31114 513 1049) (pin_at 31115 621 1071) (pin_at 53168 288 67) (pin_at 31116 624 272) (pin_at 31117 766 471) (pin_at 31118 767 742) (pin_at 343151 768 434);
Row (pin_at 31170 511 917) (pin_at 31171 513 1050) (pin_at 31172 621 1072) (pin_at 53168 288 67) (pin_at 31173 624 273) (pin_at 31174 766 472) (pin_at 31175 767 743) (pin_at 343059 768 435)].

Definition state i := nth i rows (Row z z z z z z z z).
Definition occ i:=valid (at_row i).
Definition enabled:=L 53168 288 67.
Definition wired (f:lookup_fn) l a b c :=
 match f (ReadZero.page l) (idx l) with
 | Some (RV.Eqn k w false None (VExprBinOp VBinBAnd (VExprCast n (VExprCond x y z)) m)) =>
    (k=?id l) && (w=?1) && same n (RV.num 1) && same m (RV.lit 1 (2^1-1)) &&
     same x a && same y b && same z c
 | _=>false end.
Lemma mux ps l a b c : wired (cache ps) l a b c=true ->
 drives l 1 (VExprCond a b c).
Proof.
 unfold wired,drives. rewrite cache_ok.
 destruct (row_at _ _ _) as [[k w [] [u|] e]|];try discriminate.
 destruct e;try discriminate. repeat match goal with
 | |- context [match ?x with _=>_ end] => is_var x;destruct x;try discriminate
 end.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[[[[[-> ->] A] B] C] D] E].
 now rewrite (same_ok _ _ A),(same_ok _ _ B),(same_ok _ _ C),(same_ok _ _ D),(same_ok _ _ E).
Qed.

Definition ff_b (f:lookup_fn) k l :=
 match f (ReadZero.page k) (idx k) with
 | Some (RV.Eqn j 1 true None e) => (j=?id k) && same e (RV.resize 1 (op l))
 | _=>false end.
Lemma save ps k l : ff_b (cache ps) k l=true -> saves k 1 l.
Proof.
 unfold ff_b,saves. rewrite cache_ok.
 destruct (row_at _ _ _) as [[j n c a e]|];try discriminate.
 destruct n as [|[p|p|]|];try discriminate. destruct c,a;try discriminate.
 rewrite andb_true_iff,Z.eqb_eq. intros [-> E]. now rewrite (same_ok _ _ E).
Qed.
Definition check f i:=let p:=state i in
 shape_b f (occ i) 1 && shape_b f (keep p) 1 &&
 drives_b f (kept p) 1 (la (op (occ i)) (op (keep p))) &&
 drives_b f (add p) 1 (VExprBinOp VBinLOr (op (kept p)) (op (StqFastTypeAmoCond.enable (StqFastTypeAmoWire.item i)))) &&
 shape_b f (allow p) 1 && drives_b f (pass p) 1 (la (op (add p)) (op enabled)) &&
 drives_b f (accepted p) 1 (la (op (pass p)) (op (allow p))) &&
 wired f (reset p) (node 2) (op (accepted p)) (RV.lit 1 0) &&
 ff_b f (occ i) (reset p).
Definition pages:=(620%nat::852%nat::853%nat::288%nat::ps).
Local Definition mask := Eval vm_compute in
 let zs:=map Z.of_nat pages in
 map (fun n=>existsb (Z.eqb (Z.of_nat n)) zs) (seq 0 (S (fold_right Nat.max O pages))).
Local Lemma transfer i : check (cache pages) i=check (ResultCheck.cache mask) i.
Proof.
 unfold check,shape_b,drives_b,wired,ff_b. cbv zeta.
 now rewrite !cache_ok,!ResultCheck.cache_ok.
Qed.
Lemma cert : let f:=cache pages in forallb (check f) (seq 0 64)=true.
Proof.
 assert (E:(let f:=ResultCheck.cache mask in forallb (check f) (seq 0 64))=true)
   by (vm_compute;reflexivity).
 cbv zeta in *. rewrite forallb_forall in *. intros i I. rewrite transfer. exact (E i I).
Qed.
Lemma ports i : (i<64)%nat -> let p:=state i in
 atwidth (occ i) 1 /\ atwidth (keep p) 1 /\
 drives (kept p) 1 (la (op (occ i)) (op (keep p))) /\
 drives (add p) 1 (VExprBinOp VBinLOr (op (kept p)) (op (StqFastTypeAmoCond.enable (StqFastTypeAmoWire.item i)))) /\
 atwidth (allow p) 1 /\ drives (pass p) 1 (la (op (add p)) (op enabled)) /\
 drives (accepted p) 1 (la (op (pass p)) (op (allow p))) /\
 drives (reset p) 1 (ReadZero.keep 1 (op (accepted p))) /\
 saves (occ i) 1 (reset p).
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) cert i (proj2 (in_seq 64 0 i) ltac:(lia))) as T.
 unfold check in T. rewrite !andb_true_iff in T. destruct T as ((((((((A&B)&C)&D)&E)&F)&G)&J)&K).
 refine (conj (GprPositiveMask.width _ _ _ A) (conj (GprPositiveMask.width _ _ _ B) _)).
 refine (conj (GprPositiveMask.extract _ _ _ _ C) (conj (GprPositiveMask.extract _ _ _ _ D) _)).
 refine (conj (GprPositiveMask.width _ _ _ E) (conj (GprPositiveMask.extract _ _ _ _ F) _)).
 exact (conj (GprPositiveMask.extract _ _ _ _ G) (conj (mux _ _ _ _ _ J) (save _ _ _ K))).
Qed.
End StqFastTypeQBSingleFf.
