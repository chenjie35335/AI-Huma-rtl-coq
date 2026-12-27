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
From Huma Require Import HumaDutGprOpSource HumaDutGprOpFlow HumaDutArbGate HumaDutExMulMask.
Module NpcDeepIqTree.
Import MatchTree MatchExtract GprOpSource GprOpFlow.
Definition all:=[
(Cat (Field 7 (Tap 235505 7 None 848 864)) (Cat (Cat (Cat (Cat (Cat (Field 7 (Tap 235527 7 None 848 886)) (Field 7 (Tap 235531 7 None 848 890))) (Cat (Field 7 (Tap 235533 7 None 848 892)) (Field 6 (Tap 235508 6 None 848 867)))) (Cat (Cat (Field 3 (Tap 235510 3 None 848 869)) (Field 1 (Tap 235515 1 None 848 874))) (Cat (Field 2 (Tap 276572 2 None 102 780)) (Field 1 (Tap 235528 1 None 848 887))))) (Cat (Cat (Cat (Field 1 (Tap 235532 1 None 848 891)) (Field 1 (Tap 222690 1 None 570 599))) (Cat (Field 1 (Tap 222696 1 None 570 600)) (Field 1 (Tap 222701 1 None 570 601)))) (Cat (Cat (Field 1 (Tap 235504 1 None 848 863)) (Field 1 (Tap 235525 1 None 848 884))) (Cat (Field 1 (Tap 235529 1 None 848 888)) (Field 1 (Tap 235526 1 None 848 885)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 235530 1 None 848 889)) (Field 1 (Tap 235517 1 None 848 876))) (Cat (Field 3 (Tap 235511 3 None 848 870)) (Field 7 (Tap 235512 7 None 848 871)))) (Cat (Cat (Field 32 (Tap 235514 32 None 848 873)) (Field 5 (Tap 235499 5 None 848 858))) (Cat (Field 32 (Tap 219857 32 None 23 704)) (Field 12 (Tap 235501 12 None 848 860))))) (Cat (Cat (Cat (Field 7 (Tap 220567 8 (Some 0) 42 137)) (Field 6 (Tap 220349 6 None 129 19))) (Cat (Field 1 (Tap 220352 1 None 130 465)) (Field 6 (Tap 220359 6 None 623 96)))) (Cat (Cat (Field 1 (Tap 220568 1 None 94 940)) (Zero 3)) (Cat (Field 1 (Tap 276573 1 None 67 442)) (Zero 1)))))));
(Cat (Field 7 (Tap 235540 7 None 848 899)) (Cat (Cat (Cat (Cat (Cat (Field 7 (Tap 235562 7 None 848 921)) (Field 7 (Tap 235566 7 None 848 925))) (Cat (Field 7 (Tap 235568 7 None 848 927)) (Field 6 (Tap 235543 6 None 848 902)))) (Cat (Cat (Field 3 (Tap 235545 3 None 848 904)) (Field 1 (Tap 235550 1 None 848 909))) (Cat (Field 2 (Tap 276508 2 None 103 18)) (Field 1 (Tap 235563 1 None 848 922))))) (Cat (Cat (Cat (Field 1 (Tap 235567 1 None 848 926)) (Field 1 (Tap 222714 1 None 570 602))) (Cat (Field 1 (Tap 222719 1 None 570 603)) (Field 1 (Tap 222725 1 None 570 604)))) (Cat (Cat (Field 1 (Tap 235539 1 None 848 898)) (Field 1 (Tap 235560 1 None 848 919))) (Cat (Field 1 (Tap 235564 1 None 848 923)) (Field 1 (Tap 235561 1 None 848 920)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 235565 1 None 848 924)) (Field 1 (Tap 235552 1 None 848 911))) (Cat (Field 3 (Tap 235546 3 None 848 905)) (Field 7 (Tap 235547 7 None 848 906)))) (Cat (Cat (Field 32 (Tap 235549 32 None 848 908)) (Field 5 (Tap 235534 5 None 848 893))) (Cat (Field 32 (Tap 219898 32 None 23 705)) (Field 12 (Tap 235536 12 None 848 895))))) (Cat (Cat (Cat (Field 7 (Tap 220571 8 (Some 0) 67 427)) (Field 6 (Tap 220377 6 None 156 967))) (Cat (Field 1 (Tap 220380 1 None 160 41)) (Field 6 (Tap 220386 6 None 623 97)))) (Cat (Cat (Field 1 (Tap 220573 1 None 102 745)) (Zero 3)) (Cat (Field 1 (Tap 276509 1 None 67 462)) (Zero 1)))))));
(Cat (Field 7 (Tap 235575 7 None 848 934)) (Cat (Cat (Cat (Cat (Cat (Field 7 (Tap 235597 7 None 848 956)) (Field 7 (Tap 235601 7 None 848 960))) (Cat (Field 7 (Tap 235603 7 None 848 962)) (Field 6 (Tap 235578 6 None 848 937)))) (Cat (Cat (Field 3 (Tap 235580 3 None 848 939)) (Field 1 (Tap 235585 1 None 848 944))) (Cat (Field 2 (Tap 276443 2 None 103 51)) (Field 1 (Tap 235598 1 None 848 957))))) (Cat (Cat (Cat (Field 1 (Tap 235602 1 None 848 961)) (Field 1 (Tap 222748 1 None 570 605))) (Cat (Field 1 (Tap 222753 1 None 570 606)) (Field 1 (Tap 222759 1 None 570 607)))) (Cat (Cat (Field 1 (Tap 235574 1 None 848 933)) (Field 1 (Tap 235595 1 None 848 954))) (Cat (Field 1 (Tap 235599 1 None 848 958)) (Field 1 (Tap 235596 1 None 848 955)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 235600 1 None 848 959)) (Field 1 (Tap 235587 1 None 848 946))) (Cat (Field 3 (Tap 235581 3 None 848 940)) (Field 7 (Tap 235582 7 None 848 941)))) (Cat (Cat (Field 32 (Tap 235584 32 None 848 943)) (Field 5 (Tap 235569 5 None 848 928))) (Cat (Field 32 (Tap 219939 32 None 23 706)) (Field 12 (Tap 235571 12 None 848 930))))) (Cat (Cat (Cat (Field 7 (Tap 220576 8 (Some 0) 102 746)) (Field 6 (Tap 220405 6 None 156 970))) (Cat (Field 1 (Tap 220409 1 None 160 44)) (Field 6 (Tap 220415 6 None 623 98)))) (Cat (Cat (Field 1 (Tap 220577 1 None 107 149)) (Zero 3)) (Cat (Field 1 (Tap 276444 1 None 67 482)) (Zero 1)))))));
(Cat (Field 7 (Tap 235610 7 None 848 969)) (Cat (Cat (Cat (Cat (Cat (Field 7 (Tap 235632 7 None 848 991)) (Field 7 (Tap 235636 7 None 848 995))) (Cat (Field 7 (Tap 235638 7 None 848 997)) (Field 6 (Tap 235613 6 None 848 972)))) (Cat (Cat (Field 3 (Tap 235615 3 None 848 974)) (Field 1 (Tap 235620 1 None 848 979))) (Cat (Field 2 (Tap 276384 2 None 103 81)) (Field 1 (Tap 235633 1 None 848 992))))) (Cat (Cat (Cat (Field 1 (Tap 235637 1 None 848 996)) (Field 1 (Tap 222790 1 None 570 608))) (Cat (Field 1 (Tap 222796 1 None 570 609)) (Field 1 (Tap 222801 1 None 570 610)))) (Cat (Cat (Field 1 (Tap 235609 1 None 848 968)) (Field 1 (Tap 235630 1 None 848 989))) (Cat (Field 1 (Tap 235634 1 None 848 993)) (Field 1 (Tap 235631 1 None 848 990)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 235635 1 None 848 994)) (Field 1 (Tap 235622 1 None 848 981))) (Cat (Field 3 (Tap 235616 3 None 848 975)) (Field 7 (Tap 235617 7 None 848 976)))) (Cat (Cat (Field 32 (Tap 235619 32 None 848 978)) (Field 5 (Tap 235604 5 None 848 963))) (Cat (Field 32 (Tap 219980 32 None 23 707)) (Field 12 (Tap 235606 12 None 848 965))))) (Cat (Cat (Cat (Field 7 (Tap 220580 8 (Some 0) 107 150)) (Field 6 (Tap 220434 6 None 156 973))) (Cat (Field 1 (Tap 220438 1 None 160 47)) (Field 6 (Tap 220444 6 None 623 99)))) (Cat (Cat (Field 1 (Tap 220581 1 None 113 105)) (Zero 3)) (Cat (Field 1 (Tap 276385 1 None 67 502)) (Zero 1)))))));
(Cat (Field 7 (Tap 235645 7 None 848 1004)) (Cat (Cat (Cat (Cat (Cat (Field 7 (Tap 235667 7 None 848 1026)) (Field 7 (Tap 235671 7 None 848 1030))) (Cat (Field 7 (Tap 235673 7 None 848 1032)) (Field 6 (Tap 235648 6 None 848 1007)))) (Cat (Cat (Field 3 (Tap 235650 3 None 848 1009)) (Field 1 (Tap 235655 1 None 848 1014))) (Cat (Field 2 (Tap 276323 2 None 103 108)) (Field 1 (Tap 235668 1 None 848 1027))))) (Cat (Cat (Cat (Field 1 (Tap 235672 1 None 848 1031)) (Field 1 (Tap 222845 1 None 570 611))) (Cat (Field 1 (Tap 222850 1 None 570 612)) (Field 1 (Tap 222856 1 None 570 613)))) (Cat (Cat (Field 1 (Tap 235644 1 None 848 1003)) (Field 1 (Tap 235665 1 None 848 1024))) (Cat (Field 1 (Tap 235669 1 None 848 1028)) (Field 1 (Tap 235666 1 None 848 1025)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 235670 1 None 848 1029)) (Field 1 (Tap 235657 1 None 848 1016))) (Cat (Field 3 (Tap 235651 3 None 848 1010)) (Field 7 (Tap 235652 7 None 848 1011)))) (Cat (Cat (Field 32 (Tap 235654 32 None 848 1013)) (Field 5 (Tap 235639 5 None 848 998))) (Cat (Field 32 (Tap 220020 32 None 23 708)) (Field 12 (Tap 235641 12 None 848 1000))))) (Cat (Cat (Cat (Field 7 (Tap 220585 8 (Some 0) 113 106)) (Field 6 (Tap 220463 6 None 156 976))) (Cat (Field 1 (Tap 220467 1 None 160 50)) (Field 6 (Tap 220473 6 None 623 100)))) (Cat (Cat (Field 1 (Tap 220586 1 None 117 560)) (Zero 3)) (Cat (Field 1 (Tap 276324 1 None 67 522)) (Zero 1)))))));
(Cat (Field 7 (Tap 235680 7 None 848 1039)) (Cat (Cat (Cat (Cat (Cat (Field 7 (Tap 235702 7 None 848 1061)) (Field 7 (Tap 235706 7 None 848 1065))) (Cat (Field 7 (Tap 235708 7 None 848 1067)) (Field 6 (Tap 235683 6 None 848 1042)))) (Cat (Cat (Field 3 (Tap 235685 3 None 848 1044)) (Field 1 (Tap 235690 1 None 848 1049))) (Cat (Field 2 (Tap 276261 2 None 103 132)) (Field 1 (Tap 235703 1 None 848 1062))))) (Cat (Cat (Cat (Field 1 (Tap 235707 1 None 848 1066)) (Field 1 (Tap 222909 1 None 570 614))) (Cat (Field 1 (Tap 222915 1 None 570 615)) (Field 1 (Tap 222920 1 None 570 616)))) (Cat (Cat (Field 1 (Tap 235679 1 None 848 1038)) (Field 1 (Tap 235700 1 None 848 1059))) (Cat (Field 1 (Tap 235704 1 None 848 1063)) (Field 1 (Tap 235701 1 None 848 1060)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 235705 1 None 848 1064)) (Field 1 (Tap 235692 1 None 848 1051))) (Cat (Field 3 (Tap 235686 3 None 848 1045)) (Field 7 (Tap 235687 7 None 848 1046)))) (Cat (Cat (Field 32 (Tap 235689 32 None 848 1048)) (Field 5 (Tap 235674 5 None 848 1033))) (Cat (Field 32 (Tap 220061 32 None 23 709)) (Field 12 (Tap 235676 12 None 848 1035))))) (Cat (Cat (Cat (Field 7 (Tap 220589 8 (Some 0) 117 561)) (Field 6 (Tap 220491 6 None 156 979))) (Cat (Field 1 (Tap 220494 1 None 160 53)) (Field 6 (Tap 220501 6 None 623 101)))) (Cat (Cat (Field 1 (Tap 220590 1 None 120 259)) (Zero 3)) (Cat (Field 1 (Tap 276262 1 None 67 542)) (Zero 1)))))));
(Cat (Field 7 (Tap 235715 7 None 848 1074)) (Cat (Cat (Cat (Cat (Cat (Field 7 (Tap 235737 7 None 848 1096)) (Field 7 (Tap 235741 7 None 848 1100))) (Cat (Field 7 (Tap 235743 7 None 848 1102)) (Field 6 (Tap 235718 6 None 848 1077)))) (Cat (Cat (Field 3 (Tap 235720 3 None 848 1079)) (Field 1 (Tap 235725 1 None 848 1084))) (Cat (Field 2 (Tap 276213 2 None 103 153)) (Field 1 (Tap 235738 1 None 848 1097))))) (Cat (Cat (Cat (Field 1 (Tap 235742 1 None 848 1101)) (Field 1 (Tap 222982 1 None 570 617))) (Cat (Field 1 (Tap 222988 1 None 570 618)) (Field 1 (Tap 222993 1 None 570 619)))) (Cat (Cat (Field 1 (Tap 235714 1 None 848 1073)) (Field 1 (Tap 235735 1 None 848 1094))) (Cat (Field 1 (Tap 235739 1 None 848 1098)) (Field 1 (Tap 235736 1 None 848 1095)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 235740 1 None 848 1099)) (Field 1 (Tap 235727 1 None 848 1086))) (Cat (Field 3 (Tap 235721 3 None 848 1080)) (Field 7 (Tap 235722 7 None 848 1081)))) (Cat (Cat (Field 32 (Tap 235724 32 None 848 1083)) (Field 5 (Tap 235709 5 None 848 1068))) (Cat (Field 32 (Tap 220102 32 None 23 710)) (Field 12 (Tap 235711 12 None 848 1070))))) (Cat (Cat (Cat (Field 7 (Tap 220593 8 (Some 0) 120 260)) (Field 6 (Tap 220520 6 None 156 982))) (Cat (Field 1 (Tap 220523 1 None 160 56)) (Field 6 (Tap 220530 6 None 623 102)))) (Cat (Cat (Field 1 (Tap 220595 1 None 123 586)) (Zero 3)) (Cat (Field 1 (Tap 276214 1 None 67 562)) (Zero 1)))))));
(Cat (Field 7 (Tap 235750 7 None 848 1109)) (Cat (Cat (Cat (Cat (Cat (Field 7 (Tap 235772 7 None 848 1131)) (Field 7 (Tap 235776 7 None 848 1135))) (Cat (Field 7 (Tap 235778 7 None 848 1137)) (Field 6 (Tap 235753 6 None 848 1112)))) (Cat (Cat (Field 3 (Tap 235755 3 None 848 1114)) (Field 1 (Tap 235760 1 None 848 1119))) (Cat (Field 2 (Tap 276156 2 None 103 169)) (Field 1 (Tap 235773 1 None 848 1132))))) (Cat (Cat (Cat (Field 1 (Tap 235777 1 None 848 1136)) (Field 1 (Tap 223066 1 None 570 620))) (Cat (Field 1 (Tap 223071 1 None 570 621)) (Field 1 (Tap 223077 1 None 570 622)))) (Cat (Cat (Field 1 (Tap 235749 1 None 848 1108)) (Field 1 (Tap 235770 1 None 848 1129))) (Cat (Field 1 (Tap 235774 1 None 848 1133)) (Field 1 (Tap 235771 1 None 848 1130)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 235775 1 None 848 1134)) (Field 1 (Tap 235762 1 None 848 1121))) (Cat (Field 3 (Tap 235756 3 None 848 1115)) (Field 7 (Tap 235757 7 None 848 1116)))) (Cat (Cat (Field 32 (Tap 235759 32 None 848 1118)) (Field 5 (Tap 235744 5 None 848 1103))) (Cat (Field 32 (Tap 220143 32 None 23 711)) (Field 12 (Tap 235746 12 None 848 1105))))) (Cat (Cat (Cat (Field 7 (Tap 220598 8 (Some 0) 123 587)) (Field 6 (Tap 220549 6 None 156 985))) (Cat (Field 1 (Tap 220552 1 None 160 59)) (Field 6 (Tap 220559 6 None 623 103)))) (Cat (Cat (Field 1 (Tap 220599 1 None 129 42)) (Zero 3)) (Cat (Field 1 (Tap 276157 1 None 67 580)) (Zero 1)))))))].
Definition bus i := nth i all (Zero 1).
Definition branch i:=nth i [276573;276509;276444;276385;276324;276262;276214;276157] 0.
Definition layout i:=let b:=bus i in
  width_of_tree b=168 /\
  seek b 1 1=Some (branch i,0) /\
  seek b 75 32=Some (235514+35*Z.of_nat i,0) /\
  seek b 114 3=Some (235511+35*Z.of_nat i,0) /\
  seek b 134 6=Some (235508+35*Z.of_nat i,0) /\
  seek b 131 3=Some (235510+35*Z.of_nat i,0).
Lemma wires i : (i<8)%nat -> layout i.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat split;reflexivity|]);lia. Qed.
Definition ps:=[23;42;67;94;102;103;107;113;117;120;123;129;130;156;160;570;623;848]%nat.
Lemma certificate : let f:=pages ps in forallb (ok f) all=true.
Proof. vm_compute;reflexivity. Qed.
Lemma well_bus i : (i<8)%nat -> well (bus i).
Proof. intro I. apply (checked ps). exact (proj1 (forallb_forall _ _) certificate _ (@nth_In _ i all (Zero 1) I)). Qed.
Record slot:=Slot {masked:link;gate:link}.
Inductive chain:= Initial (s:slot)|More (joined:link) (s:slot) (rest:chain).
Definition routes:=[
(More (L 224661 650 977) (Slot (L 224660 640 1) (L 224644 460 98)) (More (L 224659 649 742) (Slot (L 224658 638 2) (L 224642 460 38)) (More (L 224657 649 104) (Slot (L 224656 636 3) (L 224639 459 265)) (More (L 224655 644 340) (Slot (L 224654 634 4) (L 224637 459 205)) (More (L 224653 643 558) (Slot (L 224652 632 5) (L 224635 459 145)) (More (L 224651 642 648) (Slot (L 224650 630 6) (L 224633 459 85)) (More (L 224649 641 459) (Slot (L 224647 628 7) (L 224631 456 904)) (Initial (Slot (L 224646 626 8) (L 224629 444 45)) ))))))));
(More (L 224696 650 978) (Slot (L 224695 640 2) (L 224679 460 99)) (More (L 224694 649 743) (Slot (L 224692 638 3) (L 224677 460 39)) (More (L 224691 649 105) (Slot (L 224690 636 4) (L 224674 459 266)) (More (L 224689 644 341) (Slot (L 224688 634 5) (L 224672 459 206)) (More (L 224687 643 559) (Slot (L 224686 632 6) (L 224670 459 146)) (More (L 224685 642 649) (Slot (L 224684 630 7) (L 224668 459 86)) (More (L 224683 641 460) (Slot (L 224682 628 8) (L 224666 456 905)) (Initial (Slot (L 224681 626 9) (L 224664 444 46)) ))))))));
(More (L 224730 650 979) (Slot (L 224729 640 3) (L 224713 460 100)) (More (L 224728 649 744) (Slot (L 224727 638 4) (L 224711 460 40)) (More (L 224726 649 106) (Slot (L 224725 636 5) (L 224709 459 267)) (More (L 224724 644 342) (Slot (L 224723 634 6) (L 224707 459 207)) (More (L 224722 643 560) (Slot (L 224721 632 7) (L 224705 459 147)) (More (L 224720 642 650) (Slot (L 224719 630 8) (L 224702 459 87)) (More (L 224718 641 461) (Slot (L 224716 628 9) (L 224700 456 906)) (Initial (Slot (L 224715 626 10) (L 224698 444 47)) ))))))));
(More (L 224765 650 980) (Slot (L 224764 640 4) (L 224748 460 101)) (More (L 224763 649 745) (Slot (L 224761 638 5) (L 224746 460 41)) (More (L 224760 649 107) (Slot (L 224759 636 6) (L 224743 459 268)) (More (L 224758 644 343) (Slot (L 224757 634 7) (L 224741 459 208)) (More (L 224756 643 561) (Slot (L 224755 632 8) (L 224739 459 148)) (More (L 224754 642 651) (Slot (L 224753 630 9) (L 224737 459 88)) (More (L 224752 641 462) (Slot (L 224751 628 10) (L 224735 456 907)) (Initial (Slot (L 224750 626 11) (L 224733 444 48)) ))))))));
(More (L 224799 650 981) (Slot (L 224798 640 5) (L 224782 460 102)) (More (L 224797 649 746) (Slot (L 224796 638 6) (L 224780 460 42)) (More (L 224795 649 108) (Slot (L 224794 636 7) (L 224778 459 269)) (More (L 224793 644 344) (Slot (L 224792 634 8) (L 224776 459 209)) (More (L 224791 643 562) (Slot (L 224790 632 9) (L 224774 459 149)) (More (L 224789 642 652) (Slot (L 224788 630 10) (L 224771 459 89)) (More (L 224787 641 463) (Slot (L 224785 628 11) (L 224769 456 908)) (Initial (Slot (L 224784 626 12) (L 224767 444 49)) ))))))))].
Definition route j := nth j routes (Initial (Slot (L 0 0 0) (L 0 0 0))).
Definition top r:= match r with Initial s=>masked s|More l _ _=>l end.
Fixpoint count r:nat:=match r with Initial _=>1%nat|More _ _ t=>S (count t) end.
Definition fill168 e:=
 let v:=Arb.double 4 (Arb.double 2 (Arb.double 1 e)) in let f:=Arb.fill e in
 join 168 128 (join 40 32 v f) (Arb.double 64 (Arb.double 32 f)).
Definition gate_ok f i s :=
 GprPermitFast.shape_b f (gate s) 1 &&
 GprPermitFast.drives_b f (masked s) 168
   (VExprBinOp VBinBAnd (expr (bus i)) (fill168 (op (gate s)))).
Fixpoint check f r :=
 match r with
 | Initial s=>gate_ok f O s
 | More l s t=>check f t && gate_ok f (count t) s &&
    GprPermitFast.drives_b f l 168 (VExprBinOp VBinBOr (op (top t)) (op (masked s)))
 end.
Definition ctrl:=[444;456;459;460;626;628;630;632;634;636;638;640;641;642;643;644;649;650]%nat.
Lemma cert : let f:=WbRobMask.cache ctrl in forallb (check f) routes=true.
Proof. vm_compute;reflexivity. Qed.
Lemma checked_route j : (j<5)%nat -> count (route j)=8%nat /\ check (WbRobMask.cache ctrl) (route j)=true.
Proof.
 intro J. split;[do 5 (destruct j;[reflexivity|]);lia|].
 exact (proj1 (forallb_forall _ _) cert _ (@nth_In _ j routes (Initial (Slot (L 0 0 0) (L 0 0 0))) J)).
Qed.
End NpcDeepIqTree.
