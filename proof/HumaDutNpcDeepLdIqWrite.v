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
From Huma Require Import HumaDutNpcDeepLdIqLayout.
From Huma Require Import HumaDutGprIqCache.
Module NpcDeepLdIqWrite.
Import GprIqMask NpcDeepLdIqLayout.
Definition chains:=[
[
 Hop (L 22931 745 319) (L 22932 762 106);
 Hop (L 22929 698 17) (L 22930 755 28);
 Hop (L 22927 693 15) (L 22928 751 322);
 Hop (L 22924 688 13) (L 22926 744 983);
 Hop (L 22922 683 10) (L 22923 743 903);
 Hop (L 22921 678 19) (L 22921 678 19)];
[
 Hop (L 22991 745 321) (L 22992 762 107);
 Hop (L 22989 699 0) (L 22990 755 29);
 Hop (L 22987 693 16) (L 22988 751 323);
 Hop (L 22985 688 14) (L 22986 744 984);
 Hop (L 22983 683 11) (L 22984 743 904);
 Hop (L 22982 678 20) (L 22982 678 20)];
[
 Hop (L 23053 745 323) (L 23054 762 108);
 Hop (L 23051 699 1) (L 23052 755 30);
 Hop (L 23049 693 17) (L 23050 751 324);
 Hop (L 23046 688 15) (L 23048 744 985);
 Hop (L 23044 683 12) (L 23045 743 905);
 Hop (L 23043 678 21) (L 23043 678 21)];
[
 Hop (L 23114 745 325) (L 23115 762 109);
 Hop (L 23112 699 2) (L 23113 755 31);
 Hop (L 23110 693 18) (L 23111 751 325);
 Hop (L 23108 688 16) (L 23109 744 986);
 Hop (L 23106 683 13) (L 23107 743 906);
 Hop (L 23105 678 22) (L 23105 678 22)];
[
 Hop (L 23175 745 327) (L 23176 762 110);
 Hop (L 23173 699 3) (L 23174 755 32);
 Hop (L 23171 694 0) (L 23172 751 326);
 Hop (L 23168 688 17) (L 23170 744 987);
 Hop (L 23166 683 14) (L 23167 743 907);
 Hop (L 23165 678 23) (L 23165 678 23)];
[
 Hop (L 23235 745 329) (L 23236 762 111);
 Hop (L 23233 699 4) (L 23234 755 33);
 Hop (L 23231 694 1) (L 23232 751 327);
 Hop (L 23229 688 18) (L 23230 744 988);
 Hop (L 23227 683 15) (L 23228 743 908);
 Hop (L 23226 678 24) (L 23226 678 24)];
[
 Hop (L 23297 746 0) (L 23298 762 112);
 Hop (L 23295 699 5) (L 23296 755 34);
 Hop (L 23293 694 2) (L 23294 751 328);
 Hop (L 23290 689 0) (L 23292 744 989);
 Hop (L 23288 683 16) (L 23289 743 909);
 Hop (L 23287 678 25) (L 23287 678 25)];
[
 Hop (L 23358 746 2) (L 23359 762 113);
 Hop (L 23356 699 6) (L 23357 755 35);
 Hop (L 23354 694 3) (L 23355 751 329);
 Hop (L 23352 689 1) (L 23353 744 990);
 Hop (L 23350 683 17) (L 23351 743 910);
 Hop (L 23349 678 26) (L 23349 678 26)];
[
 Hop (L 23419 746 4) (L 23420 762 114);
 Hop (L 23417 699 7) (L 23418 755 36);
 Hop (L 23415 694 4) (L 23416 751 330);
 Hop (L 23412 689 2) (L 23414 744 991);
 Hop (L 23410 683 18) (L 23411 743 911);
 Hop (L 23409 678 27) (L 23409 678 27)];
[
 Hop (L 23480 746 6) (L 23481 762 115);
 Hop (L 23478 699 8) (L 23479 755 37);
 Hop (L 23476 694 5) (L 23477 751 331);
 Hop (L 23474 689 3) (L 23475 744 992);
 Hop (L 23472 684 0) (L 23473 743 912);
 Hop (L 23471 678 28) (L 23471 678 28)];
[
 Hop (L 23542 746 8) (L 23543 762 116);
 Hop (L 23540 699 9) (L 23541 755 38);
 Hop (L 23538 694 6) (L 23539 751 332);
 Hop (L 23535 689 4) (L 23537 744 993);
 Hop (L 23533 684 1) (L 23534 743 913);
 Hop (L 23532 678 29) (L 23532 678 29)];
[
 Hop (L 23602 746 10) (L 23603 762 117);
 Hop (L 23600 699 10) (L 23601 755 39);
 Hop (L 23598 694 7) (L 23599 751 333);
 Hop (L 23596 689 5) (L 23597 744 994);
 Hop (L 23594 684 2) (L 23595 743 914);
 Hop (L 23593 678 30) (L 23593 678 30)];
[
 Hop (L 23663 746 12) (L 23664 762 118);
 Hop (L 23661 699 11) (L 23662 755 40);
 Hop (L 23659 694 8) (L 23660 751 334);
 Hop (L 23656 689 6) (L 23658 744 995);
 Hop (L 23654 684 3) (L 23655 743 915);
 Hop (L 23653 679 0) (L 23653 679 0)];
[
 Hop (L 23724 746 14) (L 23725 762 119);
 Hop (L 23722 699 12) (L 23723 755 41);
 Hop (L 23720 694 9) (L 23721 751 335);
 Hop (L 23718 689 7) (L 23719 744 996);
 Hop (L 23716 684 4) (L 23717 743 916);
 Hop (L 23715 679 1) (L 23715 679 1)];
[
 Hop (L 23786 746 16) (L 23787 762 120);
 Hop (L 23784 700 0) (L 23785 755 42);
 Hop (L 23782 694 10) (L 23783 751 336);
 Hop (L 23779 689 8) (L 23781 744 997);
 Hop (L 23777 684 5) (L 23778 743 917);
 Hop (L 23776 679 2) (L 23776 679 2)];
[
 Hop (L 23846 746 18) (L 23847 762 121);
 Hop (L 23844 700 1) (L 23845 755 43);
 Hop (L 23842 694 11) (L 23843 751 337);
 Hop (L 23840 689 9) (L 23841 744 998);
 Hop (L 23838 684 6) (L 23839 743 918);
 Hop (L 23837 679 3) (L 23837 679 3)];
[
 Hop (L 23907 746 20) (L 23908 762 122);
 Hop (L 23905 700 2) (L 23906 755 44);
 Hop (L 23903 694 12) (L 23904 751 338);
 Hop (L 23900 689 10) (L 23902 744 999);
 Hop (L 23898 684 7) (L 23899 743 919);
 Hop (L 23897 679 4) (L 23897 679 4)];
[
 Hop (L 23968 746 22) (L 23969 762 123);
 Hop (L 23966 700 3) (L 23967 755 45);
 Hop (L 23964 695 0) (L 23965 751 339);
 Hop (L 23962 689 11) (L 23963 744 1000);
 Hop (L 23960 684 8) (L 23961 743 920);
 Hop (L 23959 679 5) (L 23959 679 5)];
[
 Hop (L 24031 747 0) (L 24032 762 124);
 Hop (L 24029 700 4) (L 24030 755 46);
 Hop (L 24027 695 1) (L 24028 751 340);
 Hop (L 24024 689 12) (L 24026 744 1001);
 Hop (L 24022 684 9) (L 24023 743 921);
 Hop (L 24021 679 6) (L 24021 679 6)];
[
 Hop (L 24093 747 2) (L 24094 762 125);
 Hop (L 24091 700 5) (L 24092 755 47);
 Hop (L 24089 695 2) (L 24090 751 341);
 Hop (L 24087 690 0) (L 24088 744 1002);
 Hop (L 24085 684 10) (L 24086 743 922);
 Hop (L 24084 679 7) (L 24084 679 7)];
[
 Hop (L 24155 747 4) (L 24156 762 126);
 Hop (L 24153 700 6) (L 24154 755 48);
 Hop (L 24151 695 3) (L 24152 751 342);
 Hop (L 24149 690 1) (L 24150 744 1003);
 Hop (L 24147 684 11) (L 24148 743 923);
 Hop (L 24146 679 8) (L 24146 679 8)];
[
 Hop (L 24219 747 6) (L 24220 762 127);
 Hop (L 24216 700 7) (L 24217 755 49);
 Hop (L 24214 695 4) (L 24215 751 343);
 Hop (L 24212 690 2) (L 24213 744 1004);
 Hop (L 24210 685 0) (L 24211 743 924);
 Hop (L 24209 679 9) (L 24209 679 9)];
[
 Hop (L 24282 747 8) (L 24283 762 128);
 Hop (L 24280 700 8) (L 24281 755 50);
 Hop (L 24278 695 5) (L 24279 751 344);
 Hop (L 24275 690 3) (L 24277 744 1005);
 Hop (L 24273 685 1) (L 24274 743 925);
 Hop (L 24272 679 10) (L 24272 679 10)];
[
 Hop (L 24344 747 10) (L 24345 762 129);
 Hop (L 24342 700 9) (L 24343 755 51);
 Hop (L 24340 695 6) (L 24341 751 345);
 Hop (L 24338 690 4) (L 24339 744 1006);
 Hop (L 24336 685 2) (L 24337 743 926);
 Hop (L 24335 679 11) (L 24335 679 11)];
[
 Hop (L 24406 747 12) (L 24407 762 130);
 Hop (L 24404 700 10) (L 24405 755 52);
 Hop (L 24402 695 7) (L 24403 751 346);
 Hop (L 24400 690 5) (L 24401 744 1007);
 Hop (L 24398 685 3) (L 24399 743 927);
 Hop (L 24397 680 0) (L 24397 680 0)];
[
 Hop (L 24468 747 14) (L 24469 762 131);
 Hop (L 24466 700 11) (L 24467 755 53);
 Hop (L 24464 695 8) (L 24465 751 347);
 Hop (L 24462 690 6) (L 24463 744 1008);
 Hop (L 24460 685 4) (L 24461 743 928);
 Hop (L 24459 680 1) (L 24459 680 1)];
[
 Hop (L 24529 747 16) (L 24530 762 132);
 Hop (L 24527 701 0) (L 24528 755 54);
 Hop (L 24525 695 9) (L 24526 751 348);
 Hop (L 24522 690 7) (L 24524 744 1009);
 Hop (L 24520 685 5) (L 24521 743 929);
 Hop (L 24519 680 2) (L 24519 680 2)];
[
 Hop (L 24589 747 18) (L 24590 762 133);
 Hop (L 24587 701 1) (L 24588 755 55);
 Hop (L 24585 695 10) (L 24586 751 349);
 Hop (L 24583 690 8) (L 24584 744 1010);
 Hop (L 24581 685 6) (L 24582 743 930);
 Hop (L 24580 680 3) (L 24580 680 3)];
[
 Hop (L 24651 747 20) (L 24652 762 134);
 Hop (L 24649 701 2) (L 24650 755 56);
 Hop (L 24647 695 11) (L 24648 751 350);
 Hop (L 24643 690 9) (L 24646 744 1011);
 Hop (L 24641 685 7) (L 24642 743 931);
 Hop (L 24640 680 4) (L 24640 680 4)];
[
 Hop (L 24712 747 22) (L 24713 762 135);
 Hop (L 24710 701 3) (L 24711 755 57);
 Hop (L 24708 696 0) (L 24709 751 351);
 Hop (L 24706 690 10) (L 24707 744 1012);
 Hop (L 24704 685 8) (L 24705 743 932);
 Hop (L 24703 680 5) (L 24703 680 5)];
[
 Hop (L 24774 748 0) (L 24775 762 136);
 Hop (L 24772 701 4) (L 24773 755 58);
 Hop (L 24770 696 1) (L 24771 751 352);
 Hop (L 24767 690 11) (L 24769 744 1013);
 Hop (L 24765 685 9) (L 24766 743 933);
 Hop (L 24764 680 6) (L 24764 680 6)];
[
 Hop (L 24834 748 2) (L 24835 762 137);
 Hop (L 24832 701 5) (L 24833 755 59);
 Hop (L 24830 696 2) (L 24831 751 353);
 Hop (L 24828 691 0) (L 24829 744 1014);
 Hop (L 24826 685 10) (L 24827 743 934);
 Hop (L 24825 680 7) (L 24825 680 7)];
[
 Hop (L 24895 748 4) (L 24896 762 138);
 Hop (L 24893 701 6) (L 24894 755 60);
 Hop (L 24891 696 3) (L 24892 751 354);
 Hop (L 24888 691 1) (L 24890 744 1015);
 Hop (L 24886 685 11) (L 24887 743 935);
 Hop (L 24885 680 8) (L 24885 680 8)];
[
 Hop (L 24956 748 6) (L 24957 762 139);
 Hop (L 24954 701 7) (L 24955 755 61);
 Hop (L 24952 696 4) (L 24953 751 355);
 Hop (L 24950 691 2) (L 24951 744 1016);
 Hop (L 24948 686 0) (L 24949 743 936);
 Hop (L 24947 680 9) (L 24947 680 9)];
[
 Hop (L 25019 748 8) (L 25020 762 140);
 Hop (L 25017 701 8) (L 25018 755 62);
 Hop (L 25015 696 5) (L 25016 751 356);
 Hop (L 25012 691 3) (L 25014 744 1017);
 Hop (L 25010 686 1) (L 25011 743 937);
 Hop (L 25009 680 10) (L 25009 680 10)];
[
 Hop (L 25079 748 10) (L 25080 762 141);
 Hop (L 25077 701 9) (L 25078 755 63);
 Hop (L 25075 696 6) (L 25076 751 357);
 Hop (L 25073 691 4) (L 25074 744 1018);
 Hop (L 25071 686 2) (L 25072 743 938);
 Hop (L 25070 680 11) (L 25070 680 11)];
[
 Hop (L 25140 748 12) (L 25141 762 142);
 Hop (L 25138 701 10) (L 25139 755 64);
 Hop (L 25136 696 7) (L 25137 751 358);
 Hop (L 25133 691 5) (L 25135 744 1019);
 Hop (L 25131 686 3) (L 25132 743 939);
 Hop (L 25130 681 0) (L 25130 681 0)];
[
 Hop (L 25201 748 14) (L 25202 762 143);
 Hop (L 25199 701 11) (L 25200 755 65);
 Hop (L 25197 696 8) (L 25198 751 359);
 Hop (L 25195 691 6) (L 25196 744 1020);
 Hop (L 25193 686 4) (L 25194 743 940);
 Hop (L 25192 681 1) (L 25192 681 1)];
[
 Hop (L 25263 748 16) (L 25264 762 144);
 Hop (L 25261 702 0) (L 25262 755 66);
 Hop (L 25259 696 9) (L 25260 751 360);
 Hop (L 25256 691 7) (L 25258 744 1021);
 Hop (L 25254 686 5) (L 25255 743 941);
 Hop (L 25253 681 2) (L 25253 681 2)];
[
 Hop (L 25323 748 18) (L 25324 762 145);
 Hop (L 25321 702 1) (L 25322 755 67);
 Hop (L 25319 696 10) (L 25320 751 361);
 Hop (L 25317 691 8) (L 25318 744 1022);
 Hop (L 25315 686 6) (L 25316 743 942);
 Hop (L 25314 681 3) (L 25314 681 3)];
[
 Hop (L 25384 748 20) (L 25385 762 146);
 Hop (L 25382 702 2) (L 25383 755 68);
 Hop (L 25380 696 11) (L 25381 751 362);
 Hop (L 25377 691 9) (L 25379 744 1023);
 Hop (L 25375 686 7) (L 25376 743 943);
 Hop (L 25374 681 4) (L 25374 681 4)];
[
 Hop (L 25445 748 22) (L 25446 762 147);
 Hop (L 25443 702 3) (L 25444 755 69);
 Hop (L 25441 697 0) (L 25442 751 363);
 Hop (L 25439 691 10) (L 25440 744 1024);
 Hop (L 25437 686 8) (L 25438 743 944);
 Hop (L 25436 681 5) (L 25436 681 5)];
[
 Hop (L 25507 749 0) (L 25508 762 148);
 Hop (L 25505 702 4) (L 25506 755 70);
 Hop (L 25503 697 1) (L 25504 751 364);
 Hop (L 25500 691 11) (L 25502 744 1025);
 Hop (L 25498 686 9) (L 25499 743 945);
 Hop (L 25497 681 6) (L 25497 681 6)];
[
 Hop (L 25568 749 2) (L 25569 762 149);
 Hop (L 25565 702 5) (L 25566 755 71);
 Hop (L 25563 697 2) (L 25564 751 365);
 Hop (L 25561 692 0) (L 25562 744 1026);
 Hop (L 25559 686 10) (L 25560 743 946);
 Hop (L 25558 681 7) (L 25558 681 7)];
[
 Hop (L 25631 749 4) (L 25632 762 150);
 Hop (L 25629 702 6) (L 25630 755 72);
 Hop (L 25627 697 3) (L 25628 751 366);
 Hop (L 25624 692 1) (L 25626 744 1027);
 Hop (L 25622 686 11) (L 25623 743 947);
 Hop (L 25621 681 8) (L 25621 681 8)];
[
 Hop (L 25694 749 6) (L 25695 762 151);
 Hop (L 25692 702 7) (L 25693 755 73);
 Hop (L 25690 697 4) (L 25691 751 367);
 Hop (L 25688 692 2) (L 25689 744 1028);
 Hop (L 25686 687 0) (L 25687 743 948);
 Hop (L 25685 681 9) (L 25685 681 9)];
[
 Hop (L 25757 749 8) (L 25758 762 152);
 Hop (L 25755 702 8) (L 25756 755 74);
 Hop (L 25753 697 5) (L 25754 751 368);
 Hop (L 25751 692 3) (L 25752 744 1029);
 Hop (L 25749 687 1) (L 25750 743 949);
 Hop (L 25748 681 10) (L 25748 681 10)];
[
 Hop (L 25820 749 10) (L 25821 762 153);
 Hop (L 25817 702 9) (L 25818 755 75);
 Hop (L 25815 697 6) (L 25816 751 369);
 Hop (L 25813 692 4) (L 25814 744 1030);
 Hop (L 25811 687 2) (L 25812 743 950);
 Hop (L 25810 681 11) (L 25810 681 11)];
[
 Hop (L 25883 749 12) (L 25884 762 154);
 Hop (L 25881 702 10) (L 25882 755 76);
 Hop (L 25879 697 7) (L 25880 751 370);
 Hop (L 25875 692 5) (L 25878 744 1031);
 Hop (L 25873 687 3) (L 25874 743 951);
 Hop (L 25872 682 0) (L 25872 682 0)];
[
 Hop (L 25946 749 14) (L 25947 762 155);
 Hop (L 25944 702 11) (L 25945 755 77);
 Hop (L 25942 697 8) (L 25943 751 371);
 Hop (L 25940 692 6) (L 25941 744 1032);
 Hop (L 25938 687 4) (L 25939 743 952);
 Hop (L 25937 682 1) (L 25937 682 1)];
[
 Hop (L 26008 749 16) (L 26009 762 156);
 Hop (L 26006 703 0) (L 26007 755 78);
 Hop (L 26004 697 9) (L 26005 751 372);
 Hop (L 26001 692 7) (L 26003 744 1033);
 Hop (L 25999 687 5) (L 26000 743 953);
 Hop (L 25998 682 2) (L 25998 682 2)];
[
 Hop (L 26068 749 18) (L 26069 762 157);
 Hop (L 26066 703 1) (L 26067 755 79);
 Hop (L 26064 697 10) (L 26065 751 373);
 Hop (L 26062 692 8) (L 26063 744 1034);
 Hop (L 26060 687 6) (L 26061 743 954);
 Hop (L 26059 682 3) (L 26059 682 3)];
[
 Hop (L 26130 749 20) (L 26131 762 158);
 Hop (L 26128 703 2) (L 26129 755 80);
 Hop (L 26126 697 11) (L 26127 751 374);
 Hop (L 26123 692 9) (L 26125 744 1035);
 Hop (L 26121 687 7) (L 26122 743 955);
 Hop (L 26120 682 4) (L 26120 682 4)];
[
 Hop (L 26191 749 22) (L 26192 762 159);
 Hop (L 26189 703 3) (L 26190 755 81);
 Hop (L 26187 698 0) (L 26188 751 375);
 Hop (L 26185 692 10) (L 26186 744 1036);
 Hop (L 26183 687 8) (L 26184 743 956);
 Hop (L 26182 682 5) (L 26182 682 5)];
[
 Hop (L 26252 750 0) (L 26253 762 160);
 Hop (L 26250 703 4) (L 26251 755 82);
 Hop (L 26248 698 1) (L 26249 751 376);
 Hop (L 26245 692 11) (L 26247 744 1037);
 Hop (L 26243 687 9) (L 26244 743 957);
 Hop (L 26242 682 6) (L 26242 682 6)];
[
 Hop (L 26312 750 2) (L 26313 762 161);
 Hop (L 26310 703 5) (L 26311 755 83);
 Hop (L 26308 698 2) (L 26309 751 377);
 Hop (L 26306 693 0) (L 26307 744 1038);
 Hop (L 26304 687 10) (L 26305 743 958);
 Hop (L 26303 682 7) (L 26303 682 7)];
[
 Hop (L 26373 750 4) (L 26374 762 162);
 Hop (L 26371 703 6) (L 26372 755 84);
 Hop (L 26369 698 3) (L 26370 751 378);
 Hop (L 26366 693 1) (L 26368 744 1039);
 Hop (L 26364 687 11) (L 26365 743 959);
 Hop (L 26363 682 8) (L 26363 682 8)];
[
 Hop (L 26433 750 6) (L 26434 762 163);
 Hop (L 26431 703 7) (L 26432 755 85);
 Hop (L 26429 698 4) (L 26430 751 379);
 Hop (L 26427 693 2) (L 26428 744 1040);
 Hop (L 26425 688 0) (L 26426 743 960);
 Hop (L 26424 682 9) (L 26424 682 9)];
[
 Hop (L 26494 750 8) (L 26495 762 164);
 Hop (L 26492 703 8) (L 26493 755 86);
 Hop (L 26490 698 5) (L 26491 751 380);
 Hop (L 26487 693 3) (L 26489 744 1041);
 Hop (L 26485 688 1) (L 26486 743 961);
 Hop (L 26484 682 10) (L 26484 682 10)];
[
 Hop (L 26554 750 10) (L 26555 762 165);
 Hop (L 26552 703 9) (L 26553 755 87);
 Hop (L 26550 698 6) (L 26551 751 381);
 Hop (L 26548 693 4) (L 26549 744 1042);
 Hop (L 26546 688 2) (L 26547 743 962);
 Hop (L 26545 682 11) (L 26545 682 11)];
[
 Hop (L 26616 750 12) (L 26617 762 166);
 Hop (L 26614 703 10) (L 26615 755 88);
 Hop (L 26612 698 7) (L 26613 751 382);
 Hop (L 26609 693 5) (L 26611 744 1043);
 Hop (L 26607 688 3) (L 26608 743 963);
 Hop (L 26606 683 0) (L 26606 683 0)];
[
 Hop (L 26677 750 14) (L 26678 762 167);
 Hop (L 26675 703 11) (L 26676 755 89);
 Hop (L 26673 698 8) (L 26674 751 383);
 Hop (L 26671 693 6) (L 26672 744 1044);
 Hop (L 26669 688 4) (L 26670 743 964);
 Hop (L 26668 683 1) (L 26668 683 1)];
[
 Hop (L 26739 750 16) (L 26740 762 168);
 Hop (L 26737 704 0) (L 26738 755 90);
 Hop (L 26735 698 9) (L 26736 751 384);
 Hop (L 26732 693 7) (L 26734 744 1045);
 Hop (L 26730 688 5) (L 26731 743 965);
 Hop (L 26729 683 2) (L 26729 683 2)];
[
 Hop (L 26799 750 18) (L 26800 762 169);
 Hop (L 26797 704 1) (L 26798 755 91);
 Hop (L 26795 698 10) (L 26796 751 385);
 Hop (L 26793 693 8) (L 26794 744 1046);
 Hop (L 26791 688 6) (L 26792 743 966);
 Hop (L 26790 683 3) (L 26790 683 3)]].
Definition route i:=nth i chains [].
Definition cache_pages:=[526;541;575;620;643;678;679;680;681;682;683;684;685;686;687;688;689;690;691;692;693;694;695;696;697;698;699;700;701;702;703;704;743;744;745;746;747;748;749;750;751;755;762]%nat.
Lemma cert : let f:=WbRobMask.cache cache_pages in
 forallb (fun i=>check f incoming (put i) (route i)) (seq 0 64)=true.
Proof. apply (GprIqCache.sound [false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;true;true;true;true;true;true;true;true;false;false;false;true;false;false;false;false;false;false;true] cache_pages incoming put route (seq 0 64)).
  vm_compute. reflexivity. Qed.
Lemma count i : (i<64)%nat -> List.length (route i)=6%nat.
Proof. intro I. do 64 (destruct i;[reflexivity|]);lia. Qed.
Lemma write d st i j :
 observed d st -> (i<64)%nat -> owner st (put i) 6 j ->
 word st (id (top (route i)))=GprOpIqPacket.payload (word st (NpcDeepLdIqLayout.port j)).
Proof.
 intros H I V.
 pose proof (proj1 (forallb_forall _ _) cert i (proj2 (in_seq 64 0 i) ltac:(lia))) as C.
 exact (selected d st H _ _ _ j _ 6 C (count _ I) data V).
Qed.
End NpcDeepLdIqWrite.
