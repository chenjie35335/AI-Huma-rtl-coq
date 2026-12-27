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
Module GprOpIqTree.
Import MatchTree MatchExtract GprOpSource GprOpFlow.
Definition all := [
 (Cat (Cat (Cat (Cat (Field 7 (Tap 235505 7 None 848 864)) (Cat (Field 7 (Tap 235527 7 None 848 886)) (Field 7 (Tap 235531 7 None 848 890)))) (Cat (Cat (Field 7 (Tap 235533 7 None 848 892)) (Field 6 (Tap 235508 6 None 848 867))) (Cat (Field 3 (Tap 235510 3 None 848 869)) (Field 1 (Tap 235515 1 None 848 874))))) (Cat (Cat (Cat (Field 1 (Tap 235503 1 None 848 862)) (Field 2 (Tap 276596 2 None 67 444))) (Cat (Field 1 (Tap 235532 1 None 848 891)) (Field 1 (Tap 222690 1 None 570 599)))) (Cat (Cat (Field 1 (Tap 222696 1 None 570 600)) (Field 1 (Tap 222701 1 None 570 601))) (Cat (Field 1 (Tap 235504 1 None 848 863)) (Field 1 (Tap 235525 1 None 848 884)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 235529 1 None 848 888)) (Field 1 (Tap 235526 1 None 848 885))) (Cat (Field 1 (Tap 235530 1 None 848 889)) (Field 1 (Tap 235517 1 None 848 876)))) (Cat (Cat (Field 3 (Tap 235511 3 None 848 870)) (Field 7 (Tap 235512 7 None 848 871))) (Cat (Field 32 (Tap 276597 32 None 67 445)) (Field 5 (Tap 235499 5 None 848 858))))) (Cat (Cat (Cat (Field 32 (Tap 219857 32 None 23 704)) (Field 12 (Tap 235501 12 None 848 860))) (Cat (Field 7 (Tap 220567 8 (Some 0) 42 137)) (Field 6 (Tap 220349 6 None 129 19)))) (Cat (Cat (Field 1 (Tap 220352 1 None 130 465)) (Field 6 (Tap 220359 6 None 623 96))) (Cat (Field 1 (Tap 220568 1 None 94 940)) (Field 5 (Tap 276582 5 None 17 340)))))));
 (Cat (Cat (Cat (Cat (Field 7 (Tap 235540 7 None 848 899)) (Cat (Field 7 (Tap 235562 7 None 848 921)) (Field 7 (Tap 235566 7 None 848 925)))) (Cat (Cat (Field 7 (Tap 235568 7 None 848 927)) (Field 6 (Tap 235543 6 None 848 902))) (Cat (Field 3 (Tap 235545 3 None 848 904)) (Field 1 (Tap 235550 1 None 848 909))))) (Cat (Cat (Cat (Field 1 (Tap 235538 1 None 848 897)) (Field 2 (Tap 276530 2 None 67 464))) (Cat (Field 1 (Tap 235567 1 None 848 926)) (Field 1 (Tap 222714 1 None 570 602)))) (Cat (Cat (Field 1 (Tap 222719 1 None 570 603)) (Field 1 (Tap 222725 1 None 570 604))) (Cat (Field 1 (Tap 235539 1 None 848 898)) (Field 1 (Tap 235560 1 None 848 919)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 235564 1 None 848 923)) (Field 1 (Tap 235561 1 None 848 920))) (Cat (Field 1 (Tap 235565 1 None 848 924)) (Field 1 (Tap 235552 1 None 848 911)))) (Cat (Cat (Field 3 (Tap 235546 3 None 848 905)) (Field 7 (Tap 235547 7 None 848 906))) (Cat (Field 32 (Tap 276531 32 None 67 465)) (Field 5 (Tap 235534 5 None 848 893))))) (Cat (Cat (Cat (Field 32 (Tap 219898 32 None 23 705)) (Field 12 (Tap 235536 12 None 848 895))) (Cat (Field 7 (Tap 220571 8 (Some 0) 67 427)) (Field 6 (Tap 220377 6 None 156 967)))) (Cat (Cat (Field 1 (Tap 220380 1 None 160 41)) (Field 6 (Tap 220386 6 None 623 97))) (Cat (Field 1 (Tap 220573 1 None 102 745)) (Field 5 (Tap 276517 5 None 18 30)))))));
 (Cat (Cat (Cat (Cat (Field 7 (Tap 235575 7 None 848 934)) (Cat (Field 7 (Tap 235597 7 None 848 956)) (Field 7 (Tap 235601 7 None 848 960)))) (Cat (Cat (Field 7 (Tap 235603 7 None 848 962)) (Field 6 (Tap 235578 6 None 848 937))) (Cat (Field 3 (Tap 235580 3 None 848 939)) (Field 1 (Tap 235585 1 None 848 944))))) (Cat (Cat (Cat (Field 1 (Tap 235573 1 None 848 932)) (Field 2 (Tap 276467 2 None 67 484))) (Cat (Field 1 (Tap 235602 1 None 848 961)) (Field 1 (Tap 222748 1 None 570 605)))) (Cat (Cat (Field 1 (Tap 222753 1 None 570 606)) (Field 1 (Tap 222759 1 None 570 607))) (Cat (Field 1 (Tap 235574 1 None 848 933)) (Field 1 (Tap 235595 1 None 848 954)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 235599 1 None 848 958)) (Field 1 (Tap 235596 1 None 848 955))) (Cat (Field 1 (Tap 235600 1 None 848 959)) (Field 1 (Tap 235587 1 None 848 946)))) (Cat (Cat (Field 3 (Tap 235581 3 None 848 940)) (Field 7 (Tap 235582 7 None 848 941))) (Cat (Field 32 (Tap 276468 32 None 67 485)) (Field 5 (Tap 235569 5 None 848 928))))) (Cat (Cat (Cat (Field 32 (Tap 219939 32 None 23 706)) (Field 12 (Tap 235571 12 None 848 930))) (Cat (Field 7 (Tap 220576 8 (Some 0) 102 746)) (Field 6 (Tap 220405 6 None 156 970)))) (Cat (Cat (Field 1 (Tap 220409 1 None 160 44)) (Field 6 (Tap 220415 6 None 623 98))) (Cat (Field 1 (Tap 220577 1 None 107 149)) (Field 5 (Tap 276453 5 None 18 138)))))));
 (Cat (Cat (Cat (Cat (Field 7 (Tap 235610 7 None 848 969)) (Cat (Field 7 (Tap 235632 7 None 848 991)) (Field 7 (Tap 235636 7 None 848 995)))) (Cat (Cat (Field 7 (Tap 235638 7 None 848 997)) (Field 6 (Tap 235613 6 None 848 972))) (Cat (Field 3 (Tap 235615 3 None 848 974)) (Field 1 (Tap 235620 1 None 848 979))))) (Cat (Cat (Cat (Field 1 (Tap 235608 1 None 848 967)) (Field 2 (Tap 276406 2 None 67 504))) (Cat (Field 1 (Tap 235637 1 None 848 996)) (Field 1 (Tap 222790 1 None 570 608)))) (Cat (Cat (Field 1 (Tap 222796 1 None 570 609)) (Field 1 (Tap 222801 1 None 570 610))) (Cat (Field 1 (Tap 235609 1 None 848 968)) (Field 1 (Tap 235630 1 None 848 989)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 235634 1 None 848 993)) (Field 1 (Tap 235631 1 None 848 990))) (Cat (Field 1 (Tap 235635 1 None 848 994)) (Field 1 (Tap 235622 1 None 848 981)))) (Cat (Cat (Field 3 (Tap 235616 3 None 848 975)) (Field 7 (Tap 235617 7 None 848 976))) (Cat (Field 32 (Tap 276407 32 None 67 505)) (Field 5 (Tap 235604 5 None 848 963))))) (Cat (Cat (Cat (Field 32 (Tap 219980 32 None 23 707)) (Field 12 (Tap 235606 12 None 848 965))) (Cat (Field 7 (Tap 220580 8 (Some 0) 107 150)) (Field 6 (Tap 220434 6 None 156 973)))) (Cat (Cat (Field 1 (Tap 220438 1 None 160 47)) (Field 6 (Tap 220444 6 None 623 99))) (Cat (Field 1 (Tap 220581 1 None 113 105)) (Field 5 (Tap 276393 5 None 19 39)))))));
 (Cat (Cat (Cat (Cat (Field 7 (Tap 235645 7 None 848 1004)) (Cat (Field 7 (Tap 235667 7 None 848 1026)) (Field 7 (Tap 235671 7 None 848 1030)))) (Cat (Cat (Field 7 (Tap 235673 7 None 848 1032)) (Field 6 (Tap 235648 6 None 848 1007))) (Cat (Field 3 (Tap 235650 3 None 848 1009)) (Field 1 (Tap 235655 1 None 848 1014))))) (Cat (Cat (Cat (Field 1 (Tap 235643 1 None 848 1002)) (Field 2 (Tap 276345 2 None 67 524))) (Cat (Field 1 (Tap 235672 1 None 848 1031)) (Field 1 (Tap 222845 1 None 570 611)))) (Cat (Cat (Field 1 (Tap 222850 1 None 570 612)) (Field 1 (Tap 222856 1 None 570 613))) (Cat (Field 1 (Tap 235644 1 None 848 1003)) (Field 1 (Tap 235665 1 None 848 1024)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 235669 1 None 848 1028)) (Field 1 (Tap 235666 1 None 848 1025))) (Cat (Field 1 (Tap 235670 1 None 848 1029)) (Field 1 (Tap 235657 1 None 848 1016)))) (Cat (Cat (Field 3 (Tap 235651 3 None 848 1010)) (Field 7 (Tap 235652 7 None 848 1011))) (Cat (Field 32 (Tap 276346 32 None 67 525)) (Field 5 (Tap 235639 5 None 848 998))))) (Cat (Cat (Cat (Field 32 (Tap 220020 32 None 23 708)) (Field 12 (Tap 235641 12 None 848 1000))) (Cat (Field 7 (Tap 220585 8 (Some 0) 113 106)) (Field 6 (Tap 220463 6 None 156 976)))) (Cat (Cat (Field 1 (Tap 220467 1 None 160 50)) (Field 6 (Tap 220473 6 None 623 100))) (Cat (Field 1 (Tap 220586 1 None 117 560)) (Field 5 (Tap 276332 5 None 19 147)))))));
 (Cat (Cat (Cat (Cat (Field 7 (Tap 235680 7 None 848 1039)) (Cat (Field 7 (Tap 235702 7 None 848 1061)) (Field 7 (Tap 235706 7 None 848 1065)))) (Cat (Cat (Field 7 (Tap 235708 7 None 848 1067)) (Field 6 (Tap 235683 6 None 848 1042))) (Cat (Field 3 (Tap 235685 3 None 848 1044)) (Field 1 (Tap 235690 1 None 848 1049))))) (Cat (Cat (Cat (Field 1 (Tap 235678 1 None 848 1037)) (Field 2 (Tap 276283 2 None 67 544))) (Cat (Field 1 (Tap 235707 1 None 848 1066)) (Field 1 (Tap 222909 1 None 570 614)))) (Cat (Cat (Field 1 (Tap 222915 1 None 570 615)) (Field 1 (Tap 222920 1 None 570 616))) (Cat (Field 1 (Tap 235679 1 None 848 1038)) (Field 1 (Tap 235700 1 None 848 1059)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 235704 1 None 848 1063)) (Field 1 (Tap 235701 1 None 848 1060))) (Cat (Field 1 (Tap 235705 1 None 848 1064)) (Field 1 (Tap 235692 1 None 848 1051)))) (Cat (Cat (Field 3 (Tap 235686 3 None 848 1045)) (Field 7 (Tap 235687 7 None 848 1046))) (Cat (Field 32 (Tap 276284 32 None 67 545)) (Field 5 (Tap 235674 5 None 848 1033))))) (Cat (Cat (Cat (Field 32 (Tap 220061 32 None 23 709)) (Field 12 (Tap 235676 12 None 848 1035))) (Cat (Field 7 (Tap 220589 8 (Some 0) 117 561)) (Field 6 (Tap 220491 6 None 156 979)))) (Cat (Cat (Field 1 (Tap 220494 1 None 160 53)) (Field 6 (Tap 220501 6 None 623 101))) (Cat (Field 1 (Tap 220590 1 None 120 259)) (Field 5 (Tap 276270 5 None 20 54)))))));
 (Cat (Cat (Cat (Cat (Field 7 (Tap 235715 7 None 848 1074)) (Cat (Field 7 (Tap 235737 7 None 848 1096)) (Field 7 (Tap 235741 7 None 848 1100)))) (Cat (Cat (Field 7 (Tap 235743 7 None 848 1102)) (Field 6 (Tap 235718 6 None 848 1077))) (Cat (Field 3 (Tap 235720 3 None 848 1079)) (Field 1 (Tap 235725 1 None 848 1084))))) (Cat (Cat (Cat (Field 1 (Tap 235713 1 None 848 1072)) (Field 2 (Tap 276236 2 None 67 564))) (Cat (Field 1 (Tap 235742 1 None 848 1101)) (Field 1 (Tap 222982 1 None 570 617)))) (Cat (Cat (Field 1 (Tap 222988 1 None 570 618)) (Field 1 (Tap 222993 1 None 570 619))) (Cat (Field 1 (Tap 235714 1 None 848 1073)) (Field 1 (Tap 235735 1 None 848 1094)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 235739 1 None 848 1098)) (Field 1 (Tap 235736 1 None 848 1095))) (Cat (Field 1 (Tap 235740 1 None 848 1099)) (Field 1 (Tap 235727 1 None 848 1086)))) (Cat (Cat (Field 3 (Tap 235721 3 None 848 1080)) (Field 7 (Tap 235722 7 None 848 1081))) (Cat (Field 32 (Tap 276237 32 None 67 565)) (Field 5 (Tap 235709 5 None 848 1068))))) (Cat (Cat (Cat (Field 32 (Tap 220102 32 None 23 710)) (Field 12 (Tap 235711 12 None 848 1070))) (Cat (Field 7 (Tap 220593 8 (Some 0) 120 260)) (Field 6 (Tap 220520 6 None 156 982)))) (Cat (Cat (Field 1 (Tap 220523 1 None 160 56)) (Field 6 (Tap 220530 6 None 623 102))) (Cat (Field 1 (Tap 220595 1 None 123 586)) (Field 5 (Tap 276223 5 None 20 162)))))));
 (Cat (Cat (Cat (Cat (Field 7 (Tap 235750 7 None 848 1109)) (Cat (Field 7 (Tap 235772 7 None 848 1131)) (Field 7 (Tap 235776 7 None 848 1135)))) (Cat (Cat (Field 7 (Tap 235778 7 None 848 1137)) (Field 6 (Tap 235753 6 None 848 1112))) (Cat (Field 3 (Tap 235755 3 None 848 1114)) (Field 1 (Tap 235760 1 None 848 1119))))) (Cat (Cat (Cat (Field 1 (Tap 235748 1 None 848 1107)) (Field 2 (Tap 276178 2 None 67 582))) (Cat (Field 1 (Tap 235777 1 None 848 1136)) (Field 1 (Tap 223066 1 None 570 620)))) (Cat (Cat (Field 1 (Tap 223071 1 None 570 621)) (Field 1 (Tap 223077 1 None 570 622))) (Cat (Field 1 (Tap 235749 1 None 848 1108)) (Field 1 (Tap 235770 1 None 848 1129)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 235774 1 None 848 1133)) (Field 1 (Tap 235771 1 None 848 1130))) (Cat (Field 1 (Tap 235775 1 None 848 1134)) (Field 1 (Tap 235762 1 None 848 1121)))) (Cat (Cat (Field 3 (Tap 235756 3 None 848 1115)) (Field 7 (Tap 235757 7 None 848 1116))) (Cat (Field 32 (Tap 276179 32 None 67 583)) (Field 5 (Tap 235744 5 None 848 1103))))) (Cat (Cat (Cat (Field 32 (Tap 220143 32 None 23 711)) (Field 12 (Tap 235746 12 None 848 1105))) (Cat (Field 7 (Tap 220598 8 (Some 0) 123 587)) (Field 6 (Tap 220549 6 None 156 985)))) (Cat (Cat (Field 1 (Tap 220552 1 None 160 59)) (Field 6 (Tap 220559 6 None 623 103))) (Cat (Field 1 (Tap 220599 1 None 129 42)) (Field 5 (Tap 276165 5 None 21 67)))))))].
Definition bus i := nth i all (Zero 1).
Definition layout i:= let b:=bus i in
 width_of_tree b=168 /\
 seek b 0 5=Some (alu i,0) /\
 seek b 114 3=Some (ren Fn3 i,0) /\ seek b 107 7=Some (ren Fn7 i,0) /\
 seek b 117 1=Some (ren WordOp i,0) /\ seek b 118 1=Some (ren SrcImm i,0) /\
 seek b 119 1=Some (ren SrcPC i,0) /\ seek b 129 1=Some (enable i,0) /\
 seek b 161 7=Some (tag i,0).
Lemma wires i : (i<8)%nat -> layout i.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat split;reflexivity|]);lia. Qed.
Definition ps:list nat:=[17;18;19;20;21;23;42;67;94;102;107;113;117;120;123;129;130;156;160;570;623;848]%nat.
Lemma certificate : let f:=pages ps in forallb (ok f) all=true.
Proof. vm_compute;reflexivity. Qed.
Lemma well_bus i : (i<8)%nat -> well (bus i).
Proof. intro I. apply (checked ps). exact (proj1 (forallb_forall _ _) certificate _ (@nth_In _ i all (Zero 1) I)). Qed.
Record slot:=Slot {masked:link;gate:link}.
Inductive chain:= Initial (s:slot)|More (joined:link) (s:slot) (rest:chain).
Definition routes:=[
 (More (L 223884 650 956) (Slot (L 223883 638 15) (L 223867 460 77))
    (More (L 223882 649 721) (Slot (L 223881 636 16) (L 223865 460 17))
    (More (L 223880 649 83) (Slot (L 223878 634 17) (L 223862 459 244))
    (More (L 223877 644 319) (Slot (L 223876 632 18) (L 223860 459 184))
    (More (L 223875 643 537) (Slot (L 223874 630 19) (L 223858 459 124))
    (More (L 223873 642 627) (Slot (L 223872 628 20) (L 223856 459 64))
    (More (L 223871 641 438) (Slot (L 223870 627 0) (L 223854 456 883))
    (Initial (Slot (L 223869 625 55) (L 223852 444 24))))))))));
 (More (L 223918 650 957) (Slot (L 223917 638 16) (L 223901 460 78))
    (More (L 223916 649 722) (Slot (L 223915 636 17) (L 223899 460 18))
    (More (L 223914 649 84) (Slot (L 223913 634 18) (L 223897 459 245))
    (More (L 223912 644 320) (Slot (L 223911 632 19) (L 223895 459 185))
    (More (L 223910 643 538) (Slot (L 223909 630 20) (L 223893 459 125))
    (More (L 223908 642 628) (Slot (L 223907 629 0) (L 223891 459 65))
    (More (L 223906 641 439) (Slot (L 223905 627 1) (L 223888 456 884))
    (Initial (Slot (L 223903 625 56) (L 223886 444 25))))))))));
 (More (L 223953 650 958) (Slot (L 223952 638 17) (L 223936 460 79))
    (More (L 223951 649 723) (Slot (L 223950 636 18) (L 223934 460 19))
    (More (L 223949 649 85) (Slot (L 223947 634 19) (L 223931 459 246))
    (More (L 223946 644 321) (Slot (L 223945 632 20) (L 223929 459 186))
    (More (L 223944 643 539) (Slot (L 223943 631 0) (L 223927 459 126))
    (More (L 223942 642 629) (Slot (L 223941 629 1) (L 223925 459 66))
    (More (L 223940 641 440) (Slot (L 223939 627 2) (L 223923 456 885))
    (Initial (Slot (L 223938 625 57) (L 223921 444 26))))))))));
 (More (L 223987 650 959) (Slot (L 223986 638 18) (L 223970 460 80))
    (More (L 223985 649 724) (Slot (L 223984 636 19) (L 223968 460 20))
    (More (L 223983 649 86) (Slot (L 223981 634 20) (L 223966 459 247))
    (More (L 223980 644 322) (Slot (L 223979 633 0) (L 223964 459 187))
    (More (L 223978 643 540) (Slot (L 223977 631 1) (L 223962 459 127))
    (More (L 223976 642 630) (Slot (L 223975 629 2) (L 223960 459 67))
    (More (L 223974 641 441) (Slot (L 223973 627 3) (L 223957 456 886))
    (Initial (Slot (L 223972 625 58) (L 223955 444 27))))))))));
 (More (L 224021 650 960) (Slot (L 224020 638 19) (L 224004 460 81))
    (More (L 224019 649 725) (Slot (L 224018 636 20) (L 224002 460 21))
    (More (L 224017 649 87) (Slot (L 224015 635 0) (L 223999 459 248))
    (More (L 224014 644 323) (Slot (L 224013 633 1) (L 223997 459 188))
    (More (L 224012 643 541) (Slot (L 224011 631 2) (L 223995 459 128))
    (More (L 224010 642 631) (Slot (L 224009 629 3) (L 223993 459 68))
    (More (L 224008 641 442) (Slot (L 224007 627 4) (L 223991 456 887))
    (Initial (Slot (L 224006 625 59) (L 223989 444 28))))))))));
 (More (L 224055 650 961) (Slot (L 224054 638 20) (L 224038 460 82))
    (More (L 224053 649 726) (Slot (L 224052 637 0) (L 224036 460 22))
    (More (L 224051 649 88) (Slot (L 224050 635 1) (L 224034 459 249))
    (More (L 224049 644 324) (Slot (L 224048 633 2) (L 224032 459 189))
    (More (L 224047 643 542) (Slot (L 224046 631 3) (L 224030 459 129))
    (More (L 224045 642 632) (Slot (L 224044 629 4) (L 224028 459 69))
    (More (L 224043 641 443) (Slot (L 224042 627 5) (L 224025 456 888))
    (Initial (Slot (L 224040 625 60) (L 224023 444 29))))))))));
 (More (L 224090 650 962) (Slot (L 224089 639 0) (L 224073 460 83))
    (More (L 224088 649 727) (Slot (L 224087 637 1) (L 224071 460 23))
    (More (L 224086 649 89) (Slot (L 224084 635 2) (L 224068 459 250))
    (More (L 224083 644 325) (Slot (L 224082 633 3) (L 224066 459 190))
    (More (L 224081 643 543) (Slot (L 224080 631 4) (L 224064 459 130))
    (More (L 224079 642 633) (Slot (L 224078 629 5) (L 224062 459 70))
    (More (L 224077 641 444) (Slot (L 224076 627 6) (L 224060 456 889))
    (Initial (Slot (L 224075 625 61) (L 224058 444 30))))))))))].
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
Definition ctrl:list nat:=[444;456;459;460;625;627;628;629;630;631;632;633;634;635;636;637;638;639;641;642;643;644;649;650]%nat.
Lemma cert : let f:=WbRobMask.cache ctrl in forallb (check f) routes=true.
Proof. vm_compute;reflexivity. Qed.
Lemma checked_route j : (j<7)%nat -> count (route j)=8%nat /\ check (WbRobMask.cache ctrl) (route j)=true.
Proof.
 intro J. split;[do 7 (destruct j;[reflexivity|]);lia|].
 exact (proj1 (forallb_forall _ _) cert _ (@nth_In _ j routes (Initial (Slot (L 0 0 0) (L 0 0 0))) J)).
Qed.
End GprOpIqTree.
