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
From Huma Require Import HumaDutGprIqLayout.
From Huma Require Import HumaDutGprIqCache.
Module GprIqWrite.
Import GprIqMask GprIqLayout.
Definition chains:=[
 [
 Hop (L 17273 768 700) (L 17274 775 422);
 Hop (L 17270 756 320) (L 17271 763 216);
 Hop (L 17268 672 16) (L 17269 754 1041);
 Hop (L 17266 667 14) (L 17267 751 258);
 Hop (L 17264 662 12) (L 17265 744 898);
 Hop (L 17262 657 9) (L 17263 743 818);
 Hop (L 17261 652 0) (L 17261 652 0)];
 [
 Hop (L 17346 768 705) (L 17347 775 427);
 Hop (L 17344 756 321) (L 17345 763 217);
 Hop (L 17342 672 17) (L 17343 754 1042);
 Hop (L 17340 667 15) (L 17341 751 259);
 Hop (L 17338 662 13) (L 17339 744 899);
 Hop (L 17336 657 10) (L 17337 743 819);
 Hop (L 17335 652 1) (L 17335 652 1)];
 [
 Hop (L 17420 768 710) (L 17421 775 432);
 Hop (L 17418 756 322) (L 17419 763 218);
 Hop (L 17416 673 0) (L 17417 754 1043);
 Hop (L 17414 667 16) (L 17415 751 260);
 Hop (L 17411 662 14) (L 17412 744 900);
 Hop (L 17409 657 11) (L 17410 743 820);
 Hop (L 17408 652 2) (L 17408 652 2)];
 [
 Hop (L 17494 768 715) (L 17495 775 437);
 Hop (L 17492 756 323) (L 17493 763 219);
 Hop (L 17490 673 1) (L 17491 754 1044);
 Hop (L 17488 667 17) (L 17489 751 261);
 Hop (L 17486 662 15) (L 17487 744 901);
 Hop (L 17484 657 12) (L 17485 743 821);
 Hop (L 17483 652 3) (L 17483 652 3)];
 [
 Hop (L 17569 769 0) (L 17570 775 442);
 Hop (L 17567 756 324) (L 17568 763 220);
 Hop (L 17565 673 2) (L 17566 754 1045);
 Hop (L 17563 667 18) (L 17564 751 262);
 Hop (L 17561 662 16) (L 17562 744 902);
 Hop (L 17559 657 13) (L 17560 743 822);
 Hop (L 17558 652 4) (L 17558 652 4)];
 [
 Hop (L 17643 769 5) (L 17644 775 447);
 Hop (L 17640 756 325) (L 17641 763 221);
 Hop (L 17638 673 3) (L 17639 754 1046);
 Hop (L 17636 668 0) (L 17637 751 263);
 Hop (L 17634 662 17) (L 17635 744 903);
 Hop (L 17632 657 14) (L 17633 743 823);
 Hop (L 17631 652 5) (L 17631 652 5)];
 [
 Hop (L 17717 769 10) (L 17718 775 452);
 Hop (L 17715 757 0) (L 17716 763 222);
 Hop (L 17713 673 4) (L 17714 754 1047);
 Hop (L 17711 668 1) (L 17712 751 264);
 Hop (L 17709 662 18) (L 17710 744 904);
 Hop (L 17707 657 15) (L 17708 743 824);
 Hop (L 17706 652 6) (L 17706 652 6)];
 [
 Hop (L 17792 769 15) (L 17793 775 457);
 Hop (L 17790 757 1) (L 17791 763 223);
 Hop (L 17788 673 5) (L 17789 754 1048);
 Hop (L 17786 668 2) (L 17787 751 265);
 Hop (L 17783 663 0) (L 17784 744 905);
 Hop (L 17781 657 16) (L 17782 743 825);
 Hop (L 17780 652 7) (L 17780 652 7)];
 [
 Hop (L 17865 769 20) (L 17866 775 462);
 Hop (L 17863 757 2) (L 17864 763 224);
 Hop (L 17861 673 6) (L 17862 754 1049);
 Hop (L 17859 668 3) (L 17860 751 266);
 Hop (L 17857 663 1) (L 17858 744 906);
 Hop (L 17855 657 17) (L 17856 743 826);
 Hop (L 17854 652 8) (L 17854 652 8)];
 [
 Hop (L 17939 769 25) (L 17940 775 467);
 Hop (L 17937 757 3) (L 17938 763 225);
 Hop (L 17935 673 7) (L 17936 754 1050);
 Hop (L 17933 668 4) (L 17934 751 267);
 Hop (L 17931 663 2) (L 17932 744 907);
 Hop (L 17929 657 18) (L 17930 743 827);
 Hop (L 17928 652 9) (L 17928 652 9)];
 [
 Hop (L 18014 769 30) (L 18015 775 472);
 Hop (L 18011 757 4) (L 18012 763 226);
 Hop (L 18009 673 8) (L 18010 754 1051);
 Hop (L 18007 668 5) (L 18008 751 268);
 Hop (L 18005 663 3) (L 18006 744 908);
 Hop (L 18003 658 0) (L 18004 743 828);
 Hop (L 18002 652 10) (L 18002 652 10)];
 [
 Hop (L 18088 769 35) (L 18089 775 477);
 Hop (L 18086 757 5) (L 18087 763 227);
 Hop (L 18084 673 9) (L 18085 754 1052);
 Hop (L 18082 668 6) (L 18083 751 269);
 Hop (L 18080 663 4) (L 18081 744 909);
 Hop (L 18078 658 1) (L 18079 743 829);
 Hop (L 18077 652 11) (L 18077 652 11)];
 [
 Hop (L 18162 769 40) (L 18163 775 482);
 Hop (L 18160 757 6) (L 18161 763 228);
 Hop (L 18158 673 10) (L 18159 754 1053);
 Hop (L 18156 668 7) (L 18157 751 270);
 Hop (L 18153 663 5) (L 18154 744 910);
 Hop (L 18151 658 2) (L 18152 743 830);
 Hop (L 18150 652 12) (L 18150 652 12)];
 [
 Hop (L 18235 769 45) (L 18236 775 487);
 Hop (L 18233 757 7) (L 18234 763 229);
 Hop (L 18231 673 11) (L 18232 754 1054);
 Hop (L 18229 668 8) (L 18230 751 271);
 Hop (L 18227 663 6) (L 18228 744 911);
 Hop (L 18225 658 3) (L 18226 743 831);
 Hop (L 18224 653 0) (L 18224 653 0)];
 [
 Hop (L 18309 770 0) (L 18310 775 492);
 Hop (L 18307 757 8) (L 18308 763 230);
 Hop (L 18305 673 12) (L 18306 754 1055);
 Hop (L 18303 668 9) (L 18304 751 272);
 Hop (L 18301 663 7) (L 18302 744 912);
 Hop (L 18299 658 4) (L 18300 743 832);
 Hop (L 18298 653 1) (L 18298 653 1)];
 [
 Hop (L 18383 770 5) (L 18384 775 497);
 Hop (L 18380 757 9) (L 18381 763 231);
 Hop (L 18378 674 0) (L 18379 754 1056);
 Hop (L 18376 668 10) (L 18377 751 273);
 Hop (L 18374 663 8) (L 18375 744 913);
 Hop (L 18372 658 5) (L 18373 743 833);
 Hop (L 18371 653 2) (L 18371 653 2)];
 [
 Hop (L 18456 770 10) (L 18457 775 502);
 Hop (L 18454 757 10) (L 18455 763 232);
 Hop (L 18452 674 1) (L 18453 754 1057);
 Hop (L 18450 668 11) (L 18451 751 274);
 Hop (L 18448 663 9) (L 18449 744 914);
 Hop (L 18446 658 6) (L 18447 743 834);
 Hop (L 18445 653 3) (L 18445 653 3)];
 [
 Hop (L 18531 770 15) (L 18532 775 507);
 Hop (L 18529 757 11) (L 18530 763 233);
 Hop (L 18527 674 2) (L 18528 754 1058);
 Hop (L 18525 668 12) (L 18526 751 275);
 Hop (L 18521 663 10) (L 18522 744 915);
 Hop (L 18519 658 7) (L 18520 743 835);
 Hop (L 18518 653 4) (L 18518 653 4)];
 [
 Hop (L 18605 770 20) (L 18606 775 512);
 Hop (L 18603 757 12) (L 18604 763 234);
 Hop (L 18601 674 3) (L 18602 754 1059);
 Hop (L 18599 669 0) (L 18600 751 276);
 Hop (L 18597 663 11) (L 18598 744 916);
 Hop (L 18595 658 8) (L 18596 743 836);
 Hop (L 18594 653 5) (L 18594 653 5)];
 [
 Hop (L 18680 770 25) (L 18681 775 517);
 Hop (L 18678 758 0) (L 18679 763 235);
 Hop (L 18676 674 4) (L 18677 754 1060);
 Hop (L 18674 669 1) (L 18675 751 277);
 Hop (L 18672 663 12) (L 18673 744 917);
 Hop (L 18670 658 9) (L 18671 743 837);
 Hop (L 18669 653 6) (L 18669 653 6)];
 [
 Hop (L 18754 770 30) (L 18755 775 522);
 Hop (L 18751 758 1) (L 18752 763 236);
 Hop (L 18749 674 5) (L 18750 754 1061);
 Hop (L 18747 669 2) (L 18748 751 278);
 Hop (L 18745 664 0) (L 18746 744 918);
 Hop (L 18743 658 10) (L 18744 743 838);
 Hop (L 18742 653 7) (L 18742 653 7)];
 [
 Hop (L 18827 770 35) (L 18828 775 527);
 Hop (L 18825 758 2) (L 18826 763 237);
 Hop (L 18823 674 6) (L 18824 754 1062);
 Hop (L 18821 669 3) (L 18822 751 279);
 Hop (L 18819 664 1) (L 18820 744 919);
 Hop (L 18817 658 11) (L 18818 743 839);
 Hop (L 18816 653 8) (L 18816 653 8)];
 [
 Hop (L 18903 770 40) (L 18904 775 532);
 Hop (L 18901 758 3) (L 18902 763 238);
 Hop (L 18899 674 7) (L 18900 754 1063);
 Hop (L 18897 669 4) (L 18898 751 280);
 Hop (L 18895 664 2) (L 18896 744 920);
 Hop (L 18893 659 0) (L 18894 743 840);
 Hop (L 18892 653 9) (L 18892 653 9)];
 [
 Hop (L 18980 770 45) (L 18981 775 537);
 Hop (L 18978 758 4) (L 18979 763 239);
 Hop (L 18976 674 8) (L 18977 754 1064);
 Hop (L 18973 669 5) (L 18974 751 281);
 Hop (L 18971 664 3) (L 18972 744 921);
 Hop (L 18969 659 1) (L 18970 743 841);
 Hop (L 18968 653 10) (L 18968 653 10)];
 [
 Hop (L 19055 771 0) (L 19056 775 542);
 Hop (L 19053 758 5) (L 19054 763 240);
 Hop (L 19051 674 9) (L 19052 754 1065);
 Hop (L 19049 669 6) (L 19050 751 282);
 Hop (L 19047 664 4) (L 19048 744 922);
 Hop (L 19045 659 2) (L 19046 743 842);
 Hop (L 19044 653 11) (L 19044 653 11)];
 [
 Hop (L 19131 771 5) (L 19132 775 547);
 Hop (L 19128 758 6) (L 19129 763 241);
 Hop (L 19126 674 10) (L 19127 754 1066);
 Hop (L 19124 669 7) (L 19125 751 283);
 Hop (L 19122 664 5) (L 19123 744 923);
 Hop (L 19120 659 3) (L 19121 743 843);
 Hop (L 19119 654 0) (L 19119 654 0)];
 [
 Hop (L 19207 771 10) (L 19208 775 552);
 Hop (L 19205 758 7) (L 19206 763 242);
 Hop (L 19203 674 11) (L 19204 754 1067);
 Hop (L 19201 669 8) (L 19202 751 284);
 Hop (L 19199 664 6) (L 19200 744 924);
 Hop (L 19196 659 4) (L 19197 743 844);
 Hop (L 19195 654 1) (L 19195 654 1)];
 [
 Hop (L 19283 771 15) (L 19284 775 557);
 Hop (L 19281 758 8) (L 19282 763 243);
 Hop (L 19279 675 0) (L 19280 754 1068);
 Hop (L 19277 669 9) (L 19278 751 285);
 Hop (L 19275 664 7) (L 19276 744 925);
 Hop (L 19273 659 5) (L 19274 743 845);
 Hop (L 19272 654 2) (L 19272 654 2)];
 [
 Hop (L 19359 771 20) (L 19360 775 562);
 Hop (L 19357 758 9) (L 19358 763 244);
 Hop (L 19355 675 1) (L 19356 754 1069);
 Hop (L 19352 669 10) (L 19353 751 286);
 Hop (L 19350 664 8) (L 19351 744 926);
 Hop (L 19348 659 6) (L 19349 743 846);
 Hop (L 19347 654 3) (L 19347 654 3)];
 [
 Hop (L 19434 771 25) (L 19435 775 567);
 Hop (L 19432 758 10) (L 19433 763 245);
 Hop (L 19428 675 2) (L 19429 754 1070);
 Hop (L 19426 669 11) (L 19427 751 287);
 Hop (L 19424 664 9) (L 19425 744 927);
 Hop (L 19422 659 7) (L 19423 743 847);
 Hop (L 19421 654 4) (L 19421 654 4)];
 [
 Hop (L 19508 771 30) (L 19509 775 572);
 Hop (L 19506 758 11) (L 19507 763 246);
 Hop (L 19504 675 3) (L 19505 754 1071);
 Hop (L 19502 670 0) (L 19503 751 288);
 Hop (L 19500 664 10) (L 19501 744 928);
 Hop (L 19498 659 8) (L 19499 743 848);
 Hop (L 19496 654 5) (L 19496 654 5)];
 [
 Hop (L 19582 771 35) (L 19583 775 577);
 Hop (L 19580 759 0) (L 19581 763 247);
 Hop (L 19578 675 4) (L 19579 754 1072);
 Hop (L 19576 670 1) (L 19577 751 289);
 Hop (L 19574 664 11) (L 19575 744 929);
 Hop (L 19572 659 9) (L 19573 743 849);
 Hop (L 19571 654 6) (L 19571 654 6)];
 [
 Hop (L 19656 771 40) (L 19657 775 582);
 Hop (L 19654 759 1) (L 19655 763 248);
 Hop (L 19652 675 5) (L 19653 754 1073);
 Hop (L 19650 670 2) (L 19651 751 290);
 Hop (L 19648 665 0) (L 19649 744 930);
 Hop (L 19646 659 10) (L 19647 743 850);
 Hop (L 19645 654 7) (L 19645 654 7)];
 [
 Hop (L 19731 771 45) (L 19732 775 587);
 Hop (L 19729 759 2) (L 19730 763 249);
 Hop (L 19727 675 6) (L 19728 754 1074);
 Hop (L 19724 670 3) (L 19725 751 291);
 Hop (L 19722 665 1) (L 19723 744 931);
 Hop (L 19720 659 11) (L 19721 743 851);
 Hop (L 19719 654 8) (L 19719 654 8)];
 [
 Hop (L 19805 772 0) (L 19806 775 592);
 Hop (L 19803 759 3) (L 19804 763 250);
 Hop (L 19801 675 7) (L 19802 754 1075);
 Hop (L 19799 670 4) (L 19800 751 292);
 Hop (L 19797 665 2) (L 19798 744 932);
 Hop (L 19795 660 0) (L 19796 743 852);
 Hop (L 19794 654 9) (L 19794 654 9)];
 [
 Hop (L 19879 772 5) (L 19880 775 597);
 Hop (L 19877 759 4) (L 19878 763 251);
 Hop (L 19875 675 8) (L 19876 754 1076);
 Hop (L 19873 670 5) (L 19874 751 293);
 Hop (L 19871 665 3) (L 19872 744 933);
 Hop (L 19869 660 1) (L 19870 743 853);
 Hop (L 19867 654 10) (L 19867 654 10)];
 [
 Hop (L 19952 772 10) (L 19953 775 602);
 Hop (L 19950 759 5) (L 19951 763 252);
 Hop (L 19948 675 9) (L 19949 755 0);
 Hop (L 19946 670 6) (L 19947 751 294);
 Hop (L 19944 665 4) (L 19945 744 934);
 Hop (L 19942 660 2) (L 19943 743 854);
 Hop (L 19941 654 11) (L 19941 654 11)];
 [
 Hop (L 20027 772 15) (L 20028 775 607);
 Hop (L 20025 759 6) (L 20026 763 253);
 Hop (L 20023 675 10) (L 20024 755 1);
 Hop (L 20021 670 7) (L 20022 751 295);
 Hop (L 20019 665 5) (L 20020 744 935);
 Hop (L 20017 660 3) (L 20018 743 855);
 Hop (L 20016 655 0) (L 20016 655 0)];
 [
 Hop (L 20102 772 20) (L 20103 775 612);
 Hop (L 20100 759 7) (L 20101 763 254);
 Hop (L 20098 675 11) (L 20099 755 2);
 Hop (L 20095 670 8) (L 20096 751 296);
 Hop (L 20093 665 6) (L 20094 744 936);
 Hop (L 20091 660 4) (L 20092 743 856);
 Hop (L 20090 655 1) (L 20090 655 1)];
 [
 Hop (L 20175 772 25) (L 20176 775 617);
 Hop (L 20173 759 8) (L 20174 763 255);
 Hop (L 20171 676 0) (L 20172 755 3);
 Hop (L 20169 670 9) (L 20170 751 297);
 Hop (L 20167 665 7) (L 20168 744 937);
 Hop (L 20165 660 5) (L 20166 743 857);
 Hop (L 20164 655 2) (L 20164 655 2)];
 [
 Hop (L 20249 772 30) (L 20250 775 622);
 Hop (L 20247 759 9) (L 20248 763 256);
 Hop (L 20245 676 1) (L 20246 755 4);
 Hop (L 20243 670 10) (L 20244 751 298);
 Hop (L 20241 665 8) (L 20242 744 938);
 Hop (L 20239 660 6) (L 20240 743 858);
 Hop (L 20237 655 3) (L 20237 655 3)];
 [
 Hop (L 20324 772 35) (L 20325 775 627);
 Hop (L 20322 759 10) (L 20323 763 257);
 Hop (L 20320 676 2) (L 20321 755 5);
 Hop (L 20318 670 11) (L 20319 751 299);
 Hop (L 20316 665 9) (L 20317 744 939);
 Hop (L 20314 660 7) (L 20315 743 859);
 Hop (L 20313 655 4) (L 20313 655 4)];
 [
 Hop (L 20399 772 40) (L 20400 775 632);
 Hop (L 20397 759 11) (L 20398 763 258);
 Hop (L 20395 676 3) (L 20396 755 6);
 Hop (L 20393 671 0) (L 20394 751 300);
 Hop (L 20391 665 10) (L 20392 744 940);
 Hop (L 20389 660 8) (L 20390 743 860);
 Hop (L 20388 655 5) (L 20388 655 5)];
 [
 Hop (L 20473 772 45) (L 20474 775 637);
 Hop (L 20471 760 0) (L 20472 763 259);
 Hop (L 20469 676 4) (L 20470 755 7);
 Hop (L 20466 671 1) (L 20467 751 301);
 Hop (L 20464 665 11) (L 20465 744 941);
 Hop (L 20462 660 9) (L 20463 743 861);
 Hop (L 20461 655 6) (L 20461 655 6)];
 [
 Hop (L 20546 773 0) (L 20547 775 642);
 Hop (L 20544 760 1) (L 20545 763 260);
 Hop (L 20542 676 5) (L 20543 755 8);
 Hop (L 20540 671 2) (L 20541 751 302);
 Hop (L 20538 666 0) (L 20539 744 942);
 Hop (L 20536 660 10) (L 20537 743 862);
 Hop (L 20535 655 7) (L 20535 655 7)];
 [
 Hop (L 20620 773 5) (L 20621 775 647);
 Hop (L 20618 760 2) (L 20619 763 261);
 Hop (L 20616 676 6) (L 20617 755 9);
 Hop (L 20614 671 3) (L 20615 751 303);
 Hop (L 20612 666 1) (L 20613 744 943);
 Hop (L 20610 660 11) (L 20611 743 863);
 Hop (L 20608 655 8) (L 20608 655 8)];
 [
 Hop (L 20693 773 10) (L 20694 775 652);
 Hop (L 20691 760 3) (L 20692 763 262);
 Hop (L 20689 676 7) (L 20690 755 10);
 Hop (L 20687 671 4) (L 20688 751 304);
 Hop (L 20685 666 2) (L 20686 744 944);
 Hop (L 20683 661 0) (L 20684 743 864);
 Hop (L 20682 655 9) (L 20682 655 9)];
 [
 Hop (L 20767 773 15) (L 20768 775 657);
 Hop (L 20765 760 4) (L 20766 763 263);
 Hop (L 20763 676 8) (L 20764 755 11);
 Hop (L 20761 671 5) (L 20762 751 305);
 Hop (L 20759 666 3) (L 20760 744 945);
 Hop (L 20757 661 1) (L 20758 743 865);
 Hop (L 20756 655 10) (L 20756 655 10)];
 [
 Hop (L 20842 773 20) (L 20843 775 662);
 Hop (L 20840 760 5) (L 20841 763 264);
 Hop (L 20838 676 9) (L 20839 755 12);
 Hop (L 20835 671 6) (L 20836 751 306);
 Hop (L 20833 666 4) (L 20834 744 946);
 Hop (L 20831 661 2) (L 20832 743 866);
 Hop (L 20830 655 11) (L 20830 655 11)];
 [
 Hop (L 20917 773 25) (L 20918 775 667);
 Hop (L 20915 760 6) (L 20916 763 265);
 Hop (L 20913 676 10) (L 20914 755 13);
 Hop (L 20911 671 7) (L 20912 751 307);
 Hop (L 20909 666 5) (L 20910 744 947);
 Hop (L 20907 661 3) (L 20908 743 867);
 Hop (L 20906 656 0) (L 20906 656 0)];
 [
 Hop (L 20995 773 30) (L 20996 775 672);
 Hop (L 20992 760 7) (L 20993 763 266);
 Hop (L 20990 676 11) (L 20991 755 14);
 Hop (L 20988 671 8) (L 20989 751 308);
 Hop (L 20986 666 6) (L 20987 744 948);
 Hop (L 20984 661 4) (L 20985 743 868);
 Hop (L 20983 656 1) (L 20983 656 1)];
 [
 Hop (L 21070 773 35) (L 21071 775 677);
 Hop (L 21068 760 8) (L 21069 763 267);
 Hop (L 21066 677 0) (L 21067 755 15);
 Hop (L 21064 671 9) (L 21065 751 309);
 Hop (L 21062 666 7) (L 21063 744 949);
 Hop (L 21059 661 5) (L 21060 743 869);
 Hop (L 21058 656 2) (L 21058 656 2)];
 [
 Hop (L 21145 773 40) (L 21146 775 682);
 Hop (L 21143 760 9) (L 21144 763 268);
 Hop (L 21141 677 1) (L 21142 755 16);
 Hop (L 21139 671 10) (L 21140 751 310);
 Hop (L 21137 666 8) (L 21138 744 950);
 Hop (L 21135 661 6) (L 21136 743 870);
 Hop (L 21134 656 3) (L 21134 656 3)];
 [
 Hop (L 21222 773 45) (L 21223 775 687);
 Hop (L 21220 760 10) (L 21221 763 269);
 Hop (L 21218 677 2) (L 21219 755 17);
 Hop (L 21215 671 11) (L 21216 751 311);
 Hop (L 21213 666 9) (L 21214 744 951);
 Hop (L 21211 661 7) (L 21212 743 871);
 Hop (L 21210 656 4) (L 21210 656 4)];
 [
 Hop (L 21298 774 0) (L 21299 775 692);
 Hop (L 21296 760 11) (L 21297 763 270);
 Hop (L 21294 677 3) (L 21295 755 18);
 Hop (L 21292 672 0) (L 21293 751 312);
 Hop (L 21290 666 10) (L 21291 744 952);
 Hop (L 21288 661 8) (L 21289 743 872);
 Hop (L 21287 656 5) (L 21287 656 5)];
 [
 Hop (L 21374 774 5) (L 21375 775 697);
 Hop (L 21371 761 0) (L 21372 763 271);
 Hop (L 21369 677 4) (L 21370 755 19);
 Hop (L 21367 672 1) (L 21368 751 313);
 Hop (L 21365 666 11) (L 21366 744 953);
 Hop (L 21363 661 9) (L 21364 743 873);
 Hop (L 21362 656 6) (L 21362 656 6)];
 [
 Hop (L 21448 774 10) (L 21449 775 702);
 Hop (L 21446 761 1) (L 21447 763 272);
 Hop (L 21444 677 5) (L 21445 755 20);
 Hop (L 21442 672 2) (L 21443 751 314);
 Hop (L 21440 667 0) (L 21441 744 954);
 Hop (L 21438 661 10) (L 21439 743 874);
 Hop (L 21437 656 7) (L 21437 656 7)];
 [
 Hop (L 21523 774 15) (L 21524 775 707);
 Hop (L 21521 761 2) (L 21522 763 273);
 Hop (L 21519 677 6) (L 21520 755 21);
 Hop (L 21517 672 3) (L 21518 751 315);
 Hop (L 21515 667 1) (L 21516 744 955);
 Hop (L 21513 661 11) (L 21514 743 875);
 Hop (L 21512 656 8) (L 21512 656 8)];
 [
 Hop (L 21597 774 20) (L 21598 775 712);
 Hop (L 21595 761 3) (L 21596 763 274);
 Hop (L 21593 677 7) (L 21594 755 22);
 Hop (L 21590 672 4) (L 21591 751 316);
 Hop (L 21588 667 2) (L 21589 744 956);
 Hop (L 21586 662 0) (L 21587 743 876);
 Hop (L 21585 656 9) (L 21585 656 9)];
 [
 Hop (L 21671 774 25) (L 21672 775 717);
 Hop (L 21669 761 4) (L 21670 763 275);
 Hop (L 21667 677 8) (L 21668 755 23);
 Hop (L 21665 672 5) (L 21666 751 317);
 Hop (L 21663 667 3) (L 21664 744 957);
 Hop (L 21661 662 1) (L 21662 743 877);
 Hop (L 21660 656 10) (L 21660 656 10)];
 [
 Hop (L 21746 774 30) (L 21747 775 722);
 Hop (L 21744 761 5) (L 21745 763 276);
 Hop (L 21742 677 9) (L 21743 755 24);
 Hop (L 21740 672 6) (L 21741 751 318);
 Hop (L 21738 667 4) (L 21739 744 958);
 Hop (L 21736 662 2) (L 21737 743 878);
 Hop (L 21734 656 11) (L 21734 656 11)];
 [
 Hop (L 21820 774 35) (L 21821 775 727);
 Hop (L 21818 761 6) (L 21819 763 277);
 Hop (L 21816 677 10) (L 21817 755 25);
 Hop (L 21814 672 7) (L 21815 751 319);
 Hop (L 21812 667 5) (L 21813 744 959);
 Hop (L 21810 662 3) (L 21811 743 879);
 Hop (L 21809 657 0) (L 21809 657 0)];
 [
 Hop (L 21894 774 40) (L 21895 775 732);
 Hop (L 21892 761 7) (L 21893 763 278);
 Hop (L 21890 677 11) (L 21891 755 26);
 Hop (L 21888 672 8) (L 21889 751 320);
 Hop (L 21886 667 6) (L 21887 744 960);
 Hop (L 21884 662 4) (L 21885 743 880);
 Hop (L 21883 657 1) (L 21883 657 1)];
 [
 Hop (L 21968 774 45) (L 21969 775 737);
 Hop (L 21966 761 8) (L 21967 763 279);
 Hop (L 21964 678 0) (L 21965 755 27);
 Hop (L 21961 672 9) (L 21962 751 321);
 Hop (L 21959 667 7) (L 21960 744 961);
 Hop (L 21957 662 5) (L 21958 743 881);
 Hop (L 21956 657 2) (L 21956 657 2)]].
Definition route i:=nth i chains [].
Definition cache_pages:list nat:=[532;565;579;624;649;652;653;654;655;656;657;658;659;660;661;662;663;664;665;666;667;668;669;670;671;672;673;674;675;676;677;678;743;744;751;754;755;756;757;758;759;760;761;763;767;768;769;770;771;772;773;774;775]%nat.
Lemma cert : let f:=WbRobMask.cache cache_pages in
 forallb (fun i=>check f incoming (put i) (route i)) (seq 0 64)=true.
Proof. apply (GprIqCache.sound [
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;true;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;true;false;false;false;false;false;false;false;false;false;false;
    false;false;false;true;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;true;false;false;true;true;true;true;
    true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;
    true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;true;true;false;false;false;false;false;false;true;
    false;false;true;true;true;true;true;true;true;true;false;true;false;false;false;true;
    true;true;true;true;true;true;true;true] cache_pages incoming put route (seq 0 64)).
  vm_compute. reflexivity. Qed.
Lemma count i : (i<64)%nat -> List.length (route i)=7%nat.
Proof. intro I. do 64 (destruct i;[reflexivity|]);lia. Qed.
Lemma write d st i j :
 observed d st -> (i<64)%nat -> owner st (put i) 7 j ->
 word st (id (top (route i)))=GprOpIqPacket.payload (word st (GprOpIqRoute.port j)).
Proof.
 intros H I V.
 pose proof (proj1 (forallb_forall _ _) cert i (proj2 (in_seq 64 0 i) ltac:(lia))) as C.
 exact (selected d st H _ _ _ j _ 7 C (count _ I) data V).
Qed.
End GprIqWrite.
