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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge HumaDutEdgeRetire
 HumaDutReadLanes.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank
 HumaDutPrfPort HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.

From Huma Require Import HumaDutPc HumaDutArb HumaDutPrfWriter.
From Huma Require Import HumaDutMatchDispatch.
From Huma Require Import HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite.
From Huma Require Import HumaDutWbRobMask HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchRoutes HumaDutMatchPath HumaDutMatchMux
 HumaDutMatchReplay HumaDutStq HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutSqNextControl HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins
 HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace HumaDutReadRoute.
From Huma Require Import HumaDutGprPermitPins HumaDutExLoadBits.
Import WbRobMask GprPermitFast.
From Huma Require Import HumaDutStqFastTypeAmoTree HumaDutStqFastTypeAmoBus.
Import StqFastTypeAmoTree.
Module B165 := StqFastTypeAmoBus.
Module StqFastTypeAmoSlots.
Definition loc l delta := ReadZero.L (id l+delta) (ReadZero.page l) (idx l+Z.to_nat delta).
Definition port l delta n :=
 let m:=loc l delta in B165.Wire n (Tap (id m) n None (ReadZero.page m) (idx m)).
Definition bases := [
 (ReadZero.L 241223 852 827);
 (ReadZero.L 241586 852 1190);
 (ReadZero.L 241949 853 68);
 (ReadZero.L 242312 853 431);
 (ReadZero.L 242675 853 794);
 (ReadZero.L 243038 853 1157);
 (ReadZero.L 243203 853 1322);
 (ReadZero.L 243236 853 1355);
 (ReadZero.L 243269 853 1388);
 (ReadZero.L 243302 853 1421);
 (ReadZero.L 241256 852 860);
 (ReadZero.L 241289 852 893);
 (ReadZero.L 241322 852 926);
 (ReadZero.L 241355 852 959);
 (ReadZero.L 241388 852 992);
 (ReadZero.L 241421 852 1025);
 (ReadZero.L 241454 852 1058);
 (ReadZero.L 241487 852 1091);
 (ReadZero.L 241520 852 1124);
 (ReadZero.L 241553 852 1157);
 (ReadZero.L 241619 852 1223);
 (ReadZero.L 241652 852 1256);
 (ReadZero.L 241685 852 1289);
 (ReadZero.L 241718 852 1322);
 (ReadZero.L 241751 852 1355);
 (ReadZero.L 241784 852 1388);
 (ReadZero.L 241817 852 1421);
 (ReadZero.L 241850 852 1454);
 (ReadZero.L 241883 853 2);
 (ReadZero.L 241916 853 35);
 (ReadZero.L 241982 853 101);
 (ReadZero.L 242015 853 134);
 (ReadZero.L 242048 853 167);
 (ReadZero.L 242081 853 200);
 (ReadZero.L 242114 853 233);
 (ReadZero.L 242147 853 266);
 (ReadZero.L 242180 853 299);
 (ReadZero.L 242213 853 332);
 (ReadZero.L 242246 853 365);
 (ReadZero.L 242279 853 398);
 (ReadZero.L 242345 853 464);
 (ReadZero.L 242378 853 497);
 (ReadZero.L 242411 853 530);
 (ReadZero.L 242444 853 563);
 (ReadZero.L 242477 853 596);
 (ReadZero.L 242510 853 629);
 (ReadZero.L 242543 853 662);
 (ReadZero.L 242576 853 695);
 (ReadZero.L 242609 853 728);
 (ReadZero.L 242642 853 761);
 (ReadZero.L 242708 853 827);
 (ReadZero.L 242741 853 860);
 (ReadZero.L 242774 853 893);
 (ReadZero.L 242807 853 926);
 (ReadZero.L 242840 853 959);
 (ReadZero.L 242873 853 992);
 (ReadZero.L 242906 853 1025);
 (ReadZero.L 242939 853 1058);
 (ReadZero.L 242972 853 1091);
 (ReadZero.L 243005 853 1124);
 (ReadZero.L 243071 853 1190);
 (ReadZero.L 243104 853 1223);
 (ReadZero.L 243137 853 1256);
 (ReadZero.L 243170 853 1289)].
Definition entry i:=nth i bases (hd (ReadZero.L 0 0 0) bases).
Definition cell127 i:=loc (entry i) 11.
Definition current i:=let x:=entry i in
 (B165.Cat (B165.Cat (B165.Cat (port x 5 7) (B165.Cat (B165.Cat (port x 20 7) (port x 24 7)) (B165.Cat (port x 26 7) (port x 6 6)))) (B165.Cat (B165.Cat (B165.Cat (port x 7 3) (port x 11 1)) (B165.Cat (port x 3 1) (port x 17 1))) (B165.Cat (B165.Cat (port x 21 1) (port x 25 1)) (B165.Cat (port x 4 1) (port x 18 1))))) (B165.Cat (B165.Cat (B165.Cat (B165.Cat (port x 22 1) (port x 19 1)) (B165.Cat (port x 23 1) (port x 12 1))) (B165.Cat (B165.Cat (port x 8 3) (port x 9 7)) (B165.Cat (port x 10 32) (port x 0 5)))) (B165.Cat (B165.Cat (B165.Cat (port x 1 32) (port x 2 12)) (B165.Cat (port x 16 7) (port x 28 6))) (B165.Cat (B165.Cat (port x 27 1) (port x 13 6)) (B165.Cat (port x 15 1) (port x 14 5)))))).
Definition compact i:=nth i [
 (B165.Cat (B165.Cat (B165.Cat (B165.Cat (B165.Cat (B165.Wire 7 (Tap 235505 7 None 848 864)) (B165.Wire 7 (Tap 235527 7 None 848 886))) (B165.Cat (B165.Wire 7 (Tap 235531 7 None 848 890)) (B165.Wire 7 (Tap 235533 7 None 848 892)))) (B165.Cat (B165.Cat (B165.Wire 6 (Tap 235508 6 None 848 867)) (B165.Wire 3 (Tap 235510 3 None 848 869))) (B165.Cat (B165.Wire 1 (Tap 235515 1 None 848 874)) (B165.Wire 1 (Tap 276580 1 None 67 448))))) (B165.Cat (B165.Cat (B165.Cat (B165.Wire 1 (Tap 235524 1 None 848 883)) (B165.Zero 1)) (B165.Cat (B165.Wire 1 (Tap 235532 1 None 848 891)) (B165.Wire 1 (Tap 222690 1 None 570 599)))) (B165.Cat (B165.Cat (B165.Wire 1 (Tap 222696 1 None 570 600)) (B165.Wire 1 (Tap 222701 1 None 570 601))) (B165.Cat (B165.Wire 1 (Tap 235504 1 None 848 863)) (B165.Wire 1 (Tap 235525 1 None 848 884)))))) (B165.Cat (B165.Cat (B165.Cat (B165.Cat (B165.Wire 1 (Tap 235529 1 None 848 888)) (B165.Wire 1 (Tap 235526 1 None 848 885))) (B165.Cat (B165.Wire 1 (Tap 235530 1 None 848 889)) (B165.Wire 1 (Tap 235517 1 None 848 876)))) (B165.Cat (B165.Cat (B165.Wire 3 (Tap 235511 3 None 848 870)) (B165.Wire 7 (Tap 235512 7 None 848 871))) (B165.Cat (B165.Wire 32 (Tap 235514 32 None 848 873)) (B165.Wire 5 (Tap 235499 5 None 848 858))))) (B165.Cat (B165.Cat (B165.Cat (B165.Wire 32 (Tap 219857 32 None 23 704)) (B165.Wire 12 (Tap 235501 12 None 848 860))) (B165.Cat (B165.Wire 7 (Tap 220567 8 (Some 0) 42 137)) (B165.Wire 6 (Tap 220349 6 None 129 19)))) (B165.Cat (B165.Cat (B165.Wire 1 (Tap 220352 1 None 130 465)) (B165.Wire 6 (Tap 220359 6 None 623 96))) (B165.Cat (B165.Wire 1 (Tap 220568 1 None 94 940)) B165.Four)))));
 (B165.Cat (B165.Cat (B165.Cat (B165.Cat (B165.Cat (B165.Wire 7 (Tap 235540 7 None 848 899)) (B165.Wire 7 (Tap 235562 7 None 848 921))) (B165.Cat (B165.Wire 7 (Tap 235566 7 None 848 925)) (B165.Wire 7 (Tap 235568 7 None 848 927)))) (B165.Cat (B165.Cat (B165.Wire 6 (Tap 235543 6 None 848 902)) (B165.Wire 3 (Tap 235545 3 None 848 904))) (B165.Cat (B165.Wire 1 (Tap 235550 1 None 848 909)) (B165.Wire 1 (Tap 276515 1 None 67 468))))) (B165.Cat (B165.Cat (B165.Cat (B165.Wire 1 (Tap 235559 1 None 848 918)) (B165.Zero 1)) (B165.Cat (B165.Wire 1 (Tap 235567 1 None 848 926)) (B165.Wire 1 (Tap 222714 1 None 570 602)))) (B165.Cat (B165.Cat (B165.Wire 1 (Tap 222719 1 None 570 603)) (B165.Wire 1 (Tap 222725 1 None 570 604))) (B165.Cat (B165.Wire 1 (Tap 235539 1 None 848 898)) (B165.Wire 1 (Tap 235560 1 None 848 919)))))) (B165.Cat (B165.Cat (B165.Cat (B165.Cat (B165.Wire 1 (Tap 235564 1 None 848 923)) (B165.Wire 1 (Tap 235561 1 None 848 920))) (B165.Cat (B165.Wire 1 (Tap 235565 1 None 848 924)) (B165.Wire 1 (Tap 235552 1 None 848 911)))) (B165.Cat (B165.Cat (B165.Wire 3 (Tap 235546 3 None 848 905)) (B165.Wire 7 (Tap 235547 7 None 848 906))) (B165.Cat (B165.Wire 32 (Tap 235549 32 None 848 908)) (B165.Wire 5 (Tap 235534 5 None 848 893))))) (B165.Cat (B165.Cat (B165.Cat (B165.Wire 32 (Tap 219898 32 None 23 705)) (B165.Wire 12 (Tap 235536 12 None 848 895))) (B165.Cat (B165.Wire 7 (Tap 220571 8 (Some 0) 67 427)) (B165.Wire 6 (Tap 220377 6 None 156 967)))) (B165.Cat (B165.Cat (B165.Wire 1 (Tap 220380 1 None 160 41)) (B165.Wire 6 (Tap 220386 6 None 623 97))) (B165.Cat (B165.Wire 1 (Tap 220573 1 None 102 745)) B165.Four)))));
 (B165.Cat (B165.Cat (B165.Cat (B165.Cat (B165.Cat (B165.Wire 7 (Tap 235575 7 None 848 934)) (B165.Wire 7 (Tap 235597 7 None 848 956))) (B165.Cat (B165.Wire 7 (Tap 235601 7 None 848 960)) (B165.Wire 7 (Tap 235603 7 None 848 962)))) (B165.Cat (B165.Cat (B165.Wire 6 (Tap 235578 6 None 848 937)) (B165.Wire 3 (Tap 235580 3 None 848 939))) (B165.Cat (B165.Wire 1 (Tap 235585 1 None 848 944)) (B165.Wire 1 (Tap 276451 1 None 67 488))))) (B165.Cat (B165.Cat (B165.Cat (B165.Wire 1 (Tap 235594 1 None 848 953)) (B165.Zero 1)) (B165.Cat (B165.Wire 1 (Tap 235602 1 None 848 961)) (B165.Wire 1 (Tap 222748 1 None 570 605)))) (B165.Cat (B165.Cat (B165.Wire 1 (Tap 222753 1 None 570 606)) (B165.Wire 1 (Tap 222759 1 None 570 607))) (B165.Cat (B165.Wire 1 (Tap 235574 1 None 848 933)) (B165.Wire 1 (Tap 235595 1 None 848 954)))))) (B165.Cat (B165.Cat (B165.Cat (B165.Cat (B165.Wire 1 (Tap 235599 1 None 848 958)) (B165.Wire 1 (Tap 235596 1 None 848 955))) (B165.Cat (B165.Wire 1 (Tap 235600 1 None 848 959)) (B165.Wire 1 (Tap 235587 1 None 848 946)))) (B165.Cat (B165.Cat (B165.Wire 3 (Tap 235581 3 None 848 940)) (B165.Wire 7 (Tap 235582 7 None 848 941))) (B165.Cat (B165.Wire 32 (Tap 235584 32 None 848 943)) (B165.Wire 5 (Tap 235569 5 None 848 928))))) (B165.Cat (B165.Cat (B165.Cat (B165.Wire 32 (Tap 219939 32 None 23 706)) (B165.Wire 12 (Tap 235571 12 None 848 930))) (B165.Cat (B165.Wire 7 (Tap 220576 8 (Some 0) 102 746)) (B165.Wire 6 (Tap 220405 6 None 156 970)))) (B165.Cat (B165.Cat (B165.Wire 1 (Tap 220409 1 None 160 44)) (B165.Wire 6 (Tap 220415 6 None 623 98))) (B165.Cat (B165.Wire 1 (Tap 220577 1 None 107 149)) B165.Four)))));
 (B165.Cat (B165.Cat (B165.Cat (B165.Cat (B165.Cat (B165.Wire 7 (Tap 235610 7 None 848 969)) (B165.Wire 7 (Tap 235632 7 None 848 991))) (B165.Cat (B165.Wire 7 (Tap 235636 7 None 848 995)) (B165.Wire 7 (Tap 235638 7 None 848 997)))) (B165.Cat (B165.Cat (B165.Wire 6 (Tap 235613 6 None 848 972)) (B165.Wire 3 (Tap 235615 3 None 848 974))) (B165.Cat (B165.Wire 1 (Tap 235620 1 None 848 979)) (B165.Wire 1 (Tap 276391 1 None 67 508))))) (B165.Cat (B165.Cat (B165.Cat (B165.Wire 1 (Tap 235629 1 None 848 988)) (B165.Zero 1)) (B165.Cat (B165.Wire 1 (Tap 235637 1 None 848 996)) (B165.Wire 1 (Tap 222790 1 None 570 608)))) (B165.Cat (B165.Cat (B165.Wire 1 (Tap 222796 1 None 570 609)) (B165.Wire 1 (Tap 222801 1 None 570 610))) (B165.Cat (B165.Wire 1 (Tap 235609 1 None 848 968)) (B165.Wire 1 (Tap 235630 1 None 848 989)))))) (B165.Cat (B165.Cat (B165.Cat (B165.Cat (B165.Wire 1 (Tap 235634 1 None 848 993)) (B165.Wire 1 (Tap 235631 1 None 848 990))) (B165.Cat (B165.Wire 1 (Tap 235635 1 None 848 994)) (B165.Wire 1 (Tap 235622 1 None 848 981)))) (B165.Cat (B165.Cat (B165.Wire 3 (Tap 235616 3 None 848 975)) (B165.Wire 7 (Tap 235617 7 None 848 976))) (B165.Cat (B165.Wire 32 (Tap 235619 32 None 848 978)) (B165.Wire 5 (Tap 235604 5 None 848 963))))) (B165.Cat (B165.Cat (B165.Cat (B165.Wire 32 (Tap 219980 32 None 23 707)) (B165.Wire 12 (Tap 235606 12 None 848 965))) (B165.Cat (B165.Wire 7 (Tap 220580 8 (Some 0) 107 150)) (B165.Wire 6 (Tap 220434 6 None 156 973)))) (B165.Cat (B165.Cat (B165.Wire 1 (Tap 220438 1 None 160 47)) (B165.Wire 6 (Tap 220444 6 None 623 99))) (B165.Cat (B165.Wire 1 (Tap 220581 1 None 113 105)) B165.Four)))));
 (B165.Cat (B165.Cat (B165.Cat (B165.Cat (B165.Cat (B165.Wire 7 (Tap 235645 7 None 848 1004)) (B165.Wire 7 (Tap 235667 7 None 848 1026))) (B165.Cat (B165.Wire 7 (Tap 235671 7 None 848 1030)) (B165.Wire 7 (Tap 235673 7 None 848 1032)))) (B165.Cat (B165.Cat (B165.Wire 6 (Tap 235648 6 None 848 1007)) (B165.Wire 3 (Tap 235650 3 None 848 1009))) (B165.Cat (B165.Wire 1 (Tap 235655 1 None 848 1014)) (B165.Wire 1 (Tap 276330 1 None 67 528))))) (B165.Cat (B165.Cat (B165.Cat (B165.Wire 1 (Tap 235664 1 None 848 1023)) (B165.Zero 1)) (B165.Cat (B165.Wire 1 (Tap 235672 1 None 848 1031)) (B165.Wire 1 (Tap 222845 1 None 570 611)))) (B165.Cat (B165.Cat (B165.Wire 1 (Tap 222850 1 None 570 612)) (B165.Wire 1 (Tap 222856 1 None 570 613))) (B165.Cat (B165.Wire 1 (Tap 235644 1 None 848 1003)) (B165.Wire 1 (Tap 235665 1 None 848 1024)))))) (B165.Cat (B165.Cat (B165.Cat (B165.Cat (B165.Wire 1 (Tap 235669 1 None 848 1028)) (B165.Wire 1 (Tap 235666 1 None 848 1025))) (B165.Cat (B165.Wire 1 (Tap 235670 1 None 848 1029)) (B165.Wire 1 (Tap 235657 1 None 848 1016)))) (B165.Cat (B165.Cat (B165.Wire 3 (Tap 235651 3 None 848 1010)) (B165.Wire 7 (Tap 235652 7 None 848 1011))) (B165.Cat (B165.Wire 32 (Tap 235654 32 None 848 1013)) (B165.Wire 5 (Tap 235639 5 None 848 998))))) (B165.Cat (B165.Cat (B165.Cat (B165.Wire 32 (Tap 220020 32 None 23 708)) (B165.Wire 12 (Tap 235641 12 None 848 1000))) (B165.Cat (B165.Wire 7 (Tap 220585 8 (Some 0) 113 106)) (B165.Wire 6 (Tap 220463 6 None 156 976)))) (B165.Cat (B165.Cat (B165.Wire 1 (Tap 220467 1 None 160 50)) (B165.Wire 6 (Tap 220473 6 None 623 100))) (B165.Cat (B165.Wire 1 (Tap 220586 1 None 117 560)) B165.Four)))));
 (B165.Cat (B165.Cat (B165.Cat (B165.Cat (B165.Cat (B165.Wire 7 (Tap 235680 7 None 848 1039)) (B165.Wire 7 (Tap 235702 7 None 848 1061))) (B165.Cat (B165.Wire 7 (Tap 235706 7 None 848 1065)) (B165.Wire 7 (Tap 235708 7 None 848 1067)))) (B165.Cat (B165.Cat (B165.Wire 6 (Tap 235683 6 None 848 1042)) (B165.Wire 3 (Tap 235685 3 None 848 1044))) (B165.Cat (B165.Wire 1 (Tap 235690 1 None 848 1049)) (B165.Wire 1 (Tap 276268 1 None 67 548))))) (B165.Cat (B165.Cat (B165.Cat (B165.Wire 1 (Tap 235699 1 None 848 1058)) (B165.Zero 1)) (B165.Cat (B165.Wire 1 (Tap 235707 1 None 848 1066)) (B165.Wire 1 (Tap 222909 1 None 570 614)))) (B165.Cat (B165.Cat (B165.Wire 1 (Tap 222915 1 None 570 615)) (B165.Wire 1 (Tap 222920 1 None 570 616))) (B165.Cat (B165.Wire 1 (Tap 235679 1 None 848 1038)) (B165.Wire 1 (Tap 235700 1 None 848 1059)))))) (B165.Cat (B165.Cat (B165.Cat (B165.Cat (B165.Wire 1 (Tap 235704 1 None 848 1063)) (B165.Wire 1 (Tap 235701 1 None 848 1060))) (B165.Cat (B165.Wire 1 (Tap 235705 1 None 848 1064)) (B165.Wire 1 (Tap 235692 1 None 848 1051)))) (B165.Cat (B165.Cat (B165.Wire 3 (Tap 235686 3 None 848 1045)) (B165.Wire 7 (Tap 235687 7 None 848 1046))) (B165.Cat (B165.Wire 32 (Tap 235689 32 None 848 1048)) (B165.Wire 5 (Tap 235674 5 None 848 1033))))) (B165.Cat (B165.Cat (B165.Cat (B165.Wire 32 (Tap 220061 32 None 23 709)) (B165.Wire 12 (Tap 235676 12 None 848 1035))) (B165.Cat (B165.Wire 7 (Tap 220589 8 (Some 0) 117 561)) (B165.Wire 6 (Tap 220491 6 None 156 979)))) (B165.Cat (B165.Cat (B165.Wire 1 (Tap 220494 1 None 160 53)) (B165.Wire 6 (Tap 220501 6 None 623 101))) (B165.Cat (B165.Wire 1 (Tap 220590 1 None 120 259)) B165.Four)))));
 (B165.Cat (B165.Cat (B165.Cat (B165.Cat (B165.Cat (B165.Wire 7 (Tap 235715 7 None 848 1074)) (B165.Wire 7 (Tap 235737 7 None 848 1096))) (B165.Cat (B165.Wire 7 (Tap 235741 7 None 848 1100)) (B165.Wire 7 (Tap 235743 7 None 848 1102)))) (B165.Cat (B165.Cat (B165.Wire 6 (Tap 235718 6 None 848 1077)) (B165.Wire 3 (Tap 235720 3 None 848 1079))) (B165.Cat (B165.Wire 1 (Tap 235725 1 None 848 1084)) (B165.Wire 1 (Tap 276221 1 None 67 568))))) (B165.Cat (B165.Cat (B165.Cat (B165.Wire 1 (Tap 235734 1 None 848 1093)) (B165.Zero 1)) (B165.Cat (B165.Wire 1 (Tap 235742 1 None 848 1101)) (B165.Wire 1 (Tap 222982 1 None 570 617)))) (B165.Cat (B165.Cat (B165.Wire 1 (Tap 222988 1 None 570 618)) (B165.Wire 1 (Tap 222993 1 None 570 619))) (B165.Cat (B165.Wire 1 (Tap 235714 1 None 848 1073)) (B165.Wire 1 (Tap 235735 1 None 848 1094)))))) (B165.Cat (B165.Cat (B165.Cat (B165.Cat (B165.Wire 1 (Tap 235739 1 None 848 1098)) (B165.Wire 1 (Tap 235736 1 None 848 1095))) (B165.Cat (B165.Wire 1 (Tap 235740 1 None 848 1099)) (B165.Wire 1 (Tap 235727 1 None 848 1086)))) (B165.Cat (B165.Cat (B165.Wire 3 (Tap 235721 3 None 848 1080)) (B165.Wire 7 (Tap 235722 7 None 848 1081))) (B165.Cat (B165.Wire 32 (Tap 235724 32 None 848 1083)) (B165.Wire 5 (Tap 235709 5 None 848 1068))))) (B165.Cat (B165.Cat (B165.Cat (B165.Wire 32 (Tap 220102 32 None 23 710)) (B165.Wire 12 (Tap 235711 12 None 848 1070))) (B165.Cat (B165.Wire 7 (Tap 220593 8 (Some 0) 120 260)) (B165.Wire 6 (Tap 220520 6 None 156 982)))) (B165.Cat (B165.Cat (B165.Wire 1 (Tap 220523 1 None 160 56)) (B165.Wire 6 (Tap 220530 6 None 623 102))) (B165.Cat (B165.Wire 1 (Tap 220595 1 None 123 586)) B165.Four)))));
 (B165.Cat (B165.Cat (B165.Cat (B165.Cat (B165.Cat (B165.Wire 7 (Tap 235750 7 None 848 1109)) (B165.Wire 7 (Tap 235772 7 None 848 1131))) (B165.Cat (B165.Wire 7 (Tap 235776 7 None 848 1135)) (B165.Wire 7 (Tap 235778 7 None 848 1137)))) (B165.Cat (B165.Cat (B165.Wire 6 (Tap 235753 6 None 848 1112)) (B165.Wire 3 (Tap 235755 3 None 848 1114))) (B165.Cat (B165.Wire 1 (Tap 235760 1 None 848 1119)) (B165.Wire 1 (Tap 276163 1 None 67 586))))) (B165.Cat (B165.Cat (B165.Cat (B165.Wire 1 (Tap 235769 1 None 848 1128)) (B165.Zero 1)) (B165.Cat (B165.Wire 1 (Tap 235777 1 None 848 1136)) (B165.Wire 1 (Tap 223066 1 None 570 620)))) (B165.Cat (B165.Cat (B165.Wire 1 (Tap 223071 1 None 570 621)) (B165.Wire 1 (Tap 223077 1 None 570 622))) (B165.Cat (B165.Wire 1 (Tap 235749 1 None 848 1108)) (B165.Wire 1 (Tap 235770 1 None 848 1129)))))) (B165.Cat (B165.Cat (B165.Cat (B165.Cat (B165.Wire 1 (Tap 235774 1 None 848 1133)) (B165.Wire 1 (Tap 235771 1 None 848 1130))) (B165.Cat (B165.Wire 1 (Tap 235775 1 None 848 1134)) (B165.Wire 1 (Tap 235762 1 None 848 1121)))) (B165.Cat (B165.Cat (B165.Wire 3 (Tap 235756 3 None 848 1115)) (B165.Wire 7 (Tap 235757 7 None 848 1116))) (B165.Cat (B165.Wire 32 (Tap 235759 32 None 848 1118)) (B165.Wire 5 (Tap 235744 5 None 848 1103))))) (B165.Cat (B165.Cat (B165.Cat (B165.Wire 32 (Tap 220143 32 None 23 711)) (B165.Wire 12 (Tap 235746 12 None 848 1105))) (B165.Cat (B165.Wire 7 (Tap 220598 8 (Some 0) 123 587)) (B165.Wire 6 (Tap 220549 6 None 156 985)))) (B165.Cat (B165.Cat (B165.Wire 1 (Tap 220552 1 None 160 59)) (B165.Wire 6 (Tap 220559 6 None 623 103))) (B165.Cat (B165.Wire 1 (Tap 220599 1 None 129 42)) B165.Four)))))] (B165.Zero 168).
Definition fresh i:=nth i [
 (B165.Cat (B165.Wire 42 (Tap 224347 168 (Some 126) 650 969)) (B165.Wire 123 (Tap 224347 168 (Some 0) 650 969)));
 (B165.Cat (B165.Wire 42 (Tap 224381 168 (Some 126) 650 970)) (B165.Wire 123 (Tap 224381 168 (Some 0) 650 970)));
 (B165.Cat (B165.Wire 42 (Tap 224415 168 (Some 126) 650 971)) (B165.Wire 123 (Tap 224415 168 (Some 0) 650 971)));
 (B165.Cat (B165.Wire 42 (Tap 224449 168 (Some 126) 650 972)) (B165.Wire 123 (Tap 224449 168 (Some 0) 650 972)))] (B165.Zero 165).
Definition line i:=235515+35*Z.of_nat i.
Definition source i:=nth i [224347;224381;224415;224449] 0.
Definition whole b i k:=match B165.field b i 1 with
 | Some (Some t)=>match offset t with None=>key t=?k | _=>false end
 | _=>false end.
Definition shifted b k:=match B165.field b 123 42 with
 | Some (Some t)=>match offset t with Some x=>(x=?126)&&(key t=?k)|_=>false end
 | _=>false end.
Definition test f n b := good_bus f b && (B165.width b=?n).
Definition pages:=[23;42;67;94;102;107;113;117;120;123;129;130;156;160;570;623;650;848;852;853]%nat.
Lemma all : let f:=cache pages in forallb (fun i=>test f 165 (current i) && whole (current i) 127 (id (cell127 i))) (seq 0 64) =true /\
 forallb (fun i=>test f 165 (fresh i) && shifted (fresh i) (source i)) (seq 0 4) =true /\
 forallb (fun i=>test f 168 (compact i) && whole (compact i) 130 (line i)) (seq 0 8) =true.
Proof. vm_compute;repeat split. Qed.
Lemma inspect b n : test (cache pages) n b=true -> B165.valid b /\ B165.width b=n.
Proof.
 unfold test. rewrite andb_true_iff,Z.eqb_eq. intros [A B]. exact (conj (bus_ok _ _ A) B).
Qed.
Lemma row i : (i<64)%nat -> (B165.valid (current i) /\ B165.width (current i)=165) /\
 whole (current i) 127 (id (cell127 i))=true.
Proof.
 intro I. destruct all as [A _].
 pose proof (proj1 (forallb_forall _ _) A i (proj2 (in_seq 64 0 i) ltac:(lia))) as X.
 apply andb_true_iff in X as [V T]. exact (conj (inspect _ _ V) T).
Qed.
Lemma input_port i : (i<4)%nat -> (B165.valid (fresh i) /\ B165.width (fresh i)=165) /\
 shifted (fresh i) (source i)=true.
Proof.
 intro I. destruct all as [_ [A _]].
 pose proof (proj1 (forallb_forall _ _) A i (proj2 (in_seq 4 0 i) ltac:(lia))) as X.
 apply andb_true_iff in X as [V T]. exact (conj (inspect _ _ V) T).
Qed.
Lemma lane i : (i<8)%nat -> (B165.valid (compact i) /\ B165.width (compact i)=168) /\
 whole (compact i) 130 (line i)=true.
Proof.
 intro I. destruct all as [_ [_ A]].
 pose proof (proj1 (forallb_forall _ _) A i (proj2 (in_seq 8 0 i) ltac:(lia))) as X.
 apply andb_true_iff in X as [V T]. exact (conj (inspect _ _ V) T).
Qed.
End StqFastTypeAmoSlots.
