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
From Huma Require Import HumaDutLoadAddress HumaDutStqWrite.
Module NpcDeepLdIqTree.
Import MatchTree MatchExtract GprOpSource GprOpFlow.
Fixpoint expr tr :=
  match tr with
  | Field w t => tap_expr w t
  | Zero w => RV.lit w (if w=?5 then 3 else 0)
  | Cat a b => join (width_of_tree tr) (width_of_tree b) (expr a) (expr b)
  end.
Fixpoint contents st tr :=
  match tr with
  | Field w t => pick st w t
  | Zero w => if w=?5 then 3 else 0
  | Cat a b => parts (contents st a) (contents st b) (width_of_tree a) (width_of_tree b)
  end.
Lemma evaluate d st tr :
  observed d st -> well tr -> good d st (width_of_tree tr) (expr tr) (contents st tr).
Proof.
  intro H. induction tr;cbn [width_of_tree well expr contents].
  - intros [W T]. now apply good_tap.
  - intro W. destruct (w=?5) eqn:X;[apply Z.eqb_eq in X;subst;split;[lia|reflexivity]|]. split; [split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity].
  - intros [X [Y U]]. apply LoadAddress.combine;
      [exact (positive _ X)|split; [exact (positive _ Y)|exact U]|now apply IHtr1|now apply IHtr2].
Qed.
Lemma extract st tr o n k p : well tr -> 0<=o -> 0<n -> o+n<=width_of_tree tr ->
  seek tr o n=Some (k,p) -> cut (contents st tr) o n = cut (word st k) p n.
Proof.
  revert o. induction tr as [w t|w|a A b B];intros o T O N R E;cbn [seek well width_of_tree contents] in *.
  - rewrite (proj2 (Z.leb_le _ _) R) in E. unfold pick. destruct T as [W [L T]].
    destruct (offset t) as [h|];inversion E;subst;[apply nested;lia|reflexivity].
  - discriminate.
  - destruct T as [X [Y _]]. pose proof (positive _ X). pose proof (positive _ Y).
    destruct (o+n <=? width_of_tree b) eqn:F.
    + apply Z.leb_le in F. unfold cut at 1. rewrite StqWrite.cut_split by lia.
      rewrite (proj2 (Z.ltb_lt o (width_of_tree b)) ltac:(lia)). now apply B.
    + destruct (width_of_tree b <=? o) eqn:G;[|discriminate]. apply Z.leb_le in G.
      unfold cut at 1. rewrite StqWrite.cut_split by lia. rewrite (proj2 (Z.ltb_ge _ _) G).
      apply A;try assumption;lia.
Qed.
Definition all:=[
(Cat (Cat (Cat (Cat (Cat (Field 7 (Tap 235505 7 None 848 864)) (Field 7 (Tap 235527 7 None 848 886))) (Cat (Field 7 (Tap 235531 7 None 848 890)) (Field 7 (Tap 235533 7 None 848 892)))) (Cat (Cat (Field 6 (Tap 235508 6 None 848 867)) (Field 3 (Tap 235510 3 None 848 869))) (Cat (Field 1 (Tap 235515 1 None 848 874)) (Field 1 (Tap 235503 1 None 848 862))))) (Cat (Cat (Cat (Field 1 (Tap 235524 1 None 848 883)) (Field 1 (Tap 276581 1 None 17 334))) (Cat (Field 1 (Tap 235532 1 None 848 891)) (Field 1 (Tap 222690 1 None 570 599)))) (Cat (Cat (Field 1 (Tap 222696 1 None 570 600)) (Field 1 (Tap 222701 1 None 570 601))) (Cat (Field 1 (Tap 235504 1 None 848 863)) (Field 1 (Tap 235525 1 None 848 884)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 235529 1 None 848 888)) (Field 1 (Tap 235526 1 None 848 885))) (Cat (Field 1 (Tap 235530 1 None 848 889)) (Field 1 (Tap 235517 1 None 848 876)))) (Cat (Cat (Field 3 (Tap 235511 3 None 848 870)) (Field 7 (Tap 235512 7 None 848 871))) (Cat (Field 32 (Tap 235514 32 None 848 873)) (Field 5 (Tap 235499 5 None 848 858))))) (Cat (Cat (Cat (Field 32 (Tap 219857 32 None 23 704)) (Field 12 (Tap 235501 12 None 848 860))) (Cat (Field 7 (Tap 220567 8 (Some 0) 42 137)) (Field 6 (Tap 220349 6 None 129 19)))) (Cat (Cat (Field 1 (Tap 220352 1 None 130 465)) (Field 6 (Tap 220359 6 None 623 96))) (Cat (Field 1 (Tap 220568 1 None 94 940)) (Zero 5))))));
(Cat (Cat (Cat (Cat (Cat (Field 7 (Tap 235540 7 None 848 899)) (Field 7 (Tap 235562 7 None 848 921))) (Cat (Field 7 (Tap 235566 7 None 848 925)) (Field 7 (Tap 235568 7 None 848 927)))) (Cat (Cat (Field 6 (Tap 235543 6 None 848 902)) (Field 3 (Tap 235545 3 None 848 904))) (Cat (Field 1 (Tap 235550 1 None 848 909)) (Field 1 (Tap 235538 1 None 848 897))))) (Cat (Cat (Cat (Field 1 (Tap 235559 1 None 848 918)) (Field 1 (Tap 276516 1 None 18 24))) (Cat (Field 1 (Tap 235567 1 None 848 926)) (Field 1 (Tap 222714 1 None 570 602)))) (Cat (Cat (Field 1 (Tap 222719 1 None 570 603)) (Field 1 (Tap 222725 1 None 570 604))) (Cat (Field 1 (Tap 235539 1 None 848 898)) (Field 1 (Tap 235560 1 None 848 919)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 235564 1 None 848 923)) (Field 1 (Tap 235561 1 None 848 920))) (Cat (Field 1 (Tap 235565 1 None 848 924)) (Field 1 (Tap 235552 1 None 848 911)))) (Cat (Cat (Field 3 (Tap 235546 3 None 848 905)) (Field 7 (Tap 235547 7 None 848 906))) (Cat (Field 32 (Tap 235549 32 None 848 908)) (Field 5 (Tap 235534 5 None 848 893))))) (Cat (Cat (Cat (Field 32 (Tap 219898 32 None 23 705)) (Field 12 (Tap 235536 12 None 848 895))) (Cat (Field 7 (Tap 220571 8 (Some 0) 67 427)) (Field 6 (Tap 220377 6 None 156 967)))) (Cat (Cat (Field 1 (Tap 220380 1 None 160 41)) (Field 6 (Tap 220386 6 None 623 97))) (Cat (Field 1 (Tap 220573 1 None 102 745)) (Zero 5))))));
(Cat (Cat (Cat (Cat (Cat (Field 7 (Tap 235575 7 None 848 934)) (Field 7 (Tap 235597 7 None 848 956))) (Cat (Field 7 (Tap 235601 7 None 848 960)) (Field 7 (Tap 235603 7 None 848 962)))) (Cat (Cat (Field 6 (Tap 235578 6 None 848 937)) (Field 3 (Tap 235580 3 None 848 939))) (Cat (Field 1 (Tap 235585 1 None 848 944)) (Field 1 (Tap 235573 1 None 848 932))))) (Cat (Cat (Cat (Field 1 (Tap 235594 1 None 848 953)) (Field 1 (Tap 276452 1 None 18 132))) (Cat (Field 1 (Tap 235602 1 None 848 961)) (Field 1 (Tap 222748 1 None 570 605)))) (Cat (Cat (Field 1 (Tap 222753 1 None 570 606)) (Field 1 (Tap 222759 1 None 570 607))) (Cat (Field 1 (Tap 235574 1 None 848 933)) (Field 1 (Tap 235595 1 None 848 954)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 235599 1 None 848 958)) (Field 1 (Tap 235596 1 None 848 955))) (Cat (Field 1 (Tap 235600 1 None 848 959)) (Field 1 (Tap 235587 1 None 848 946)))) (Cat (Cat (Field 3 (Tap 235581 3 None 848 940)) (Field 7 (Tap 235582 7 None 848 941))) (Cat (Field 32 (Tap 235584 32 None 848 943)) (Field 5 (Tap 235569 5 None 848 928))))) (Cat (Cat (Cat (Field 32 (Tap 219939 32 None 23 706)) (Field 12 (Tap 235571 12 None 848 930))) (Cat (Field 7 (Tap 220576 8 (Some 0) 102 746)) (Field 6 (Tap 220405 6 None 156 970)))) (Cat (Cat (Field 1 (Tap 220409 1 None 160 44)) (Field 6 (Tap 220415 6 None 623 98))) (Cat (Field 1 (Tap 220577 1 None 107 149)) (Zero 5))))));
(Cat (Cat (Cat (Cat (Cat (Field 7 (Tap 235610 7 None 848 969)) (Field 7 (Tap 235632 7 None 848 991))) (Cat (Field 7 (Tap 235636 7 None 848 995)) (Field 7 (Tap 235638 7 None 848 997)))) (Cat (Cat (Field 6 (Tap 235613 6 None 848 972)) (Field 3 (Tap 235615 3 None 848 974))) (Cat (Field 1 (Tap 235620 1 None 848 979)) (Field 1 (Tap 235608 1 None 848 967))))) (Cat (Cat (Cat (Field 1 (Tap 235629 1 None 848 988)) (Field 1 (Tap 276392 1 None 19 33))) (Cat (Field 1 (Tap 235637 1 None 848 996)) (Field 1 (Tap 222790 1 None 570 608)))) (Cat (Cat (Field 1 (Tap 222796 1 None 570 609)) (Field 1 (Tap 222801 1 None 570 610))) (Cat (Field 1 (Tap 235609 1 None 848 968)) (Field 1 (Tap 235630 1 None 848 989)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 235634 1 None 848 993)) (Field 1 (Tap 235631 1 None 848 990))) (Cat (Field 1 (Tap 235635 1 None 848 994)) (Field 1 (Tap 235622 1 None 848 981)))) (Cat (Cat (Field 3 (Tap 235616 3 None 848 975)) (Field 7 (Tap 235617 7 None 848 976))) (Cat (Field 32 (Tap 235619 32 None 848 978)) (Field 5 (Tap 235604 5 None 848 963))))) (Cat (Cat (Cat (Field 32 (Tap 219980 32 None 23 707)) (Field 12 (Tap 235606 12 None 848 965))) (Cat (Field 7 (Tap 220580 8 (Some 0) 107 150)) (Field 6 (Tap 220434 6 None 156 973)))) (Cat (Cat (Field 1 (Tap 220438 1 None 160 47)) (Field 6 (Tap 220444 6 None 623 99))) (Cat (Field 1 (Tap 220581 1 None 113 105)) (Zero 5))))));
(Cat (Cat (Cat (Cat (Cat (Field 7 (Tap 235645 7 None 848 1004)) (Field 7 (Tap 235667 7 None 848 1026))) (Cat (Field 7 (Tap 235671 7 None 848 1030)) (Field 7 (Tap 235673 7 None 848 1032)))) (Cat (Cat (Field 6 (Tap 235648 6 None 848 1007)) (Field 3 (Tap 235650 3 None 848 1009))) (Cat (Field 1 (Tap 235655 1 None 848 1014)) (Field 1 (Tap 235643 1 None 848 1002))))) (Cat (Cat (Cat (Field 1 (Tap 235664 1 None 848 1023)) (Field 1 (Tap 276331 1 None 19 141))) (Cat (Field 1 (Tap 235672 1 None 848 1031)) (Field 1 (Tap 222845 1 None 570 611)))) (Cat (Cat (Field 1 (Tap 222850 1 None 570 612)) (Field 1 (Tap 222856 1 None 570 613))) (Cat (Field 1 (Tap 235644 1 None 848 1003)) (Field 1 (Tap 235665 1 None 848 1024)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 235669 1 None 848 1028)) (Field 1 (Tap 235666 1 None 848 1025))) (Cat (Field 1 (Tap 235670 1 None 848 1029)) (Field 1 (Tap 235657 1 None 848 1016)))) (Cat (Cat (Field 3 (Tap 235651 3 None 848 1010)) (Field 7 (Tap 235652 7 None 848 1011))) (Cat (Field 32 (Tap 235654 32 None 848 1013)) (Field 5 (Tap 235639 5 None 848 998))))) (Cat (Cat (Cat (Field 32 (Tap 220020 32 None 23 708)) (Field 12 (Tap 235641 12 None 848 1000))) (Cat (Field 7 (Tap 220585 8 (Some 0) 113 106)) (Field 6 (Tap 220463 6 None 156 976)))) (Cat (Cat (Field 1 (Tap 220467 1 None 160 50)) (Field 6 (Tap 220473 6 None 623 100))) (Cat (Field 1 (Tap 220586 1 None 117 560)) (Zero 5))))));
(Cat (Cat (Cat (Cat (Cat (Field 7 (Tap 235680 7 None 848 1039)) (Field 7 (Tap 235702 7 None 848 1061))) (Cat (Field 7 (Tap 235706 7 None 848 1065)) (Field 7 (Tap 235708 7 None 848 1067)))) (Cat (Cat (Field 6 (Tap 235683 6 None 848 1042)) (Field 3 (Tap 235685 3 None 848 1044))) (Cat (Field 1 (Tap 235690 1 None 848 1049)) (Field 1 (Tap 235678 1 None 848 1037))))) (Cat (Cat (Cat (Field 1 (Tap 235699 1 None 848 1058)) (Field 1 (Tap 276269 1 None 20 48))) (Cat (Field 1 (Tap 235707 1 None 848 1066)) (Field 1 (Tap 222909 1 None 570 614)))) (Cat (Cat (Field 1 (Tap 222915 1 None 570 615)) (Field 1 (Tap 222920 1 None 570 616))) (Cat (Field 1 (Tap 235679 1 None 848 1038)) (Field 1 (Tap 235700 1 None 848 1059)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 235704 1 None 848 1063)) (Field 1 (Tap 235701 1 None 848 1060))) (Cat (Field 1 (Tap 235705 1 None 848 1064)) (Field 1 (Tap 235692 1 None 848 1051)))) (Cat (Cat (Field 3 (Tap 235686 3 None 848 1045)) (Field 7 (Tap 235687 7 None 848 1046))) (Cat (Field 32 (Tap 235689 32 None 848 1048)) (Field 5 (Tap 235674 5 None 848 1033))))) (Cat (Cat (Cat (Field 32 (Tap 220061 32 None 23 709)) (Field 12 (Tap 235676 12 None 848 1035))) (Cat (Field 7 (Tap 220589 8 (Some 0) 117 561)) (Field 6 (Tap 220491 6 None 156 979)))) (Cat (Cat (Field 1 (Tap 220494 1 None 160 53)) (Field 6 (Tap 220501 6 None 623 101))) (Cat (Field 1 (Tap 220590 1 None 120 259)) (Zero 5))))));
(Cat (Cat (Cat (Cat (Cat (Field 7 (Tap 235715 7 None 848 1074)) (Field 7 (Tap 235737 7 None 848 1096))) (Cat (Field 7 (Tap 235741 7 None 848 1100)) (Field 7 (Tap 235743 7 None 848 1102)))) (Cat (Cat (Field 6 (Tap 235718 6 None 848 1077)) (Field 3 (Tap 235720 3 None 848 1079))) (Cat (Field 1 (Tap 235725 1 None 848 1084)) (Field 1 (Tap 235713 1 None 848 1072))))) (Cat (Cat (Cat (Field 1 (Tap 235734 1 None 848 1093)) (Field 1 (Tap 276222 1 None 20 156))) (Cat (Field 1 (Tap 235742 1 None 848 1101)) (Field 1 (Tap 222982 1 None 570 617)))) (Cat (Cat (Field 1 (Tap 222988 1 None 570 618)) (Field 1 (Tap 222993 1 None 570 619))) (Cat (Field 1 (Tap 235714 1 None 848 1073)) (Field 1 (Tap 235735 1 None 848 1094)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 235739 1 None 848 1098)) (Field 1 (Tap 235736 1 None 848 1095))) (Cat (Field 1 (Tap 235740 1 None 848 1099)) (Field 1 (Tap 235727 1 None 848 1086)))) (Cat (Cat (Field 3 (Tap 235721 3 None 848 1080)) (Field 7 (Tap 235722 7 None 848 1081))) (Cat (Field 32 (Tap 235724 32 None 848 1083)) (Field 5 (Tap 235709 5 None 848 1068))))) (Cat (Cat (Cat (Field 32 (Tap 220102 32 None 23 710)) (Field 12 (Tap 235711 12 None 848 1070))) (Cat (Field 7 (Tap 220593 8 (Some 0) 120 260)) (Field 6 (Tap 220520 6 None 156 982)))) (Cat (Cat (Field 1 (Tap 220523 1 None 160 56)) (Field 6 (Tap 220530 6 None 623 102))) (Cat (Field 1 (Tap 220595 1 None 123 586)) (Zero 5))))));
(Cat (Cat (Cat (Cat (Cat (Field 7 (Tap 235750 7 None 848 1109)) (Field 7 (Tap 235772 7 None 848 1131))) (Cat (Field 7 (Tap 235776 7 None 848 1135)) (Field 7 (Tap 235778 7 None 848 1137)))) (Cat (Cat (Field 6 (Tap 235753 6 None 848 1112)) (Field 3 (Tap 235755 3 None 848 1114))) (Cat (Field 1 (Tap 235760 1 None 848 1119)) (Field 1 (Tap 235748 1 None 848 1107))))) (Cat (Cat (Cat (Field 1 (Tap 235769 1 None 848 1128)) (Field 1 (Tap 276164 1 None 21 61))) (Cat (Field 1 (Tap 235777 1 None 848 1136)) (Field 1 (Tap 223066 1 None 570 620)))) (Cat (Cat (Field 1 (Tap 223071 1 None 570 621)) (Field 1 (Tap 223077 1 None 570 622))) (Cat (Field 1 (Tap 235749 1 None 848 1108)) (Field 1 (Tap 235770 1 None 848 1129)))))) (Cat (Cat (Cat (Cat (Field 1 (Tap 235774 1 None 848 1133)) (Field 1 (Tap 235771 1 None 848 1130))) (Cat (Field 1 (Tap 235775 1 None 848 1134)) (Field 1 (Tap 235762 1 None 848 1121)))) (Cat (Cat (Field 3 (Tap 235756 3 None 848 1115)) (Field 7 (Tap 235757 7 None 848 1116))) (Cat (Field 32 (Tap 235759 32 None 848 1118)) (Field 5 (Tap 235744 5 None 848 1103))))) (Cat (Cat (Cat (Field 32 (Tap 220143 32 None 23 711)) (Field 12 (Tap 235746 12 None 848 1105))) (Cat (Field 7 (Tap 220598 8 (Some 0) 123 587)) (Field 6 (Tap 220549 6 None 156 985)))) (Cat (Cat (Field 1 (Tap 220552 1 None 160 59)) (Field 6 (Tap 220559 6 None 623 103))) (Cat (Field 1 (Tap 220599 1 None 129 42)) (Zero 5))))))].
Definition bus i := nth i all (Zero 1).
Definition ldq i:=nth i [220359;220386;220415;220444;220473;220501;220530;220559] 0.
Definition epoch i:=nth i [220568;220573;220577;220581;220586;220590;220595;220599] 0.
Definition rob i:=nth i [220567;220571;220576;220580;220585;220589;220593;220598] 0.
Definition layout i:=let b:=bus i in
 width_of_tree b=168 /\ seek b 6 6=Some (ldq i,0) /\
 seek b 5 1=Some (epoch i,0) /\ seek b 19 7=Some (rob i,0) /\ seek b 114 3=Some (235511+35*Z.of_nat i,0).
Lemma wires i : (i<8)%nat -> layout i.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat split;reflexivity|]);lia. Qed.
Definition ps:=[17;18;19;20;21;23;42;67;94;102;107;113;117;120;123;129;130;156;160;570;623;848]%nat.
Lemma certificate : let f:=pages ps in forallb (ok f) all=true.
Proof. vm_compute;reflexivity. Qed.
Lemma well_bus i : (i<8)%nat -> well (bus i).
Proof. intro I. apply (checked ps). exact (proj1 (forallb_forall _ _) certificate _ (@nth_In _ i all (Zero 1) I)). Qed.
Record slot:=Slot {masked:link;gate:link}.
Inductive chain:= Initial (s:slot)|More (joined:link) (s:slot) (rest:chain).
Definition routes:=[
(More (L 224135 650 963) (Slot (L 224134 639 1) (L 224118 460 84)) (More (L 224133 649 728) (Slot (L 224132 637 2) (L 224116 460 24)) (More (L 224131 649 90) (Slot (L 224130 635 3) (L 224114 459 251)) (More (L 224129 644 326) (Slot (L 224127 633 4) (L 224111 459 191)) (More (L 224126 643 544) (Slot (L 224125 631 5) (L 224109 459 131)) (More (L 224124 642 634) (Slot (L 224123 629 6) (L 224107 459 71)) (More (L 224122 641 445) (Slot (L 224121 627 7) (L 224105 456 890)) (Initial (Slot (L 224120 625 62) (L 224103 444 31))))))))));
(More (L 224169 650 964) (Slot (L 224168 639 2) (L 224152 460 85)) (More (L 224167 649 729) (Slot (L 224166 637 3) (L 224150 460 25)) (More (L 224165 649 91) (Slot (L 224164 635 4) (L 224148 459 252)) (More (L 224163 644 327) (Slot (L 224162 633 5) (L 224146 459 192)) (More (L 224161 643 545) (Slot (L 224160 631 6) (L 224144 459 132)) (More (L 224159 642 635) (Slot (L 224158 629 7) (L 224142 459 72)) (More (L 224157 641 446) (Slot (L 224156 627 8) (L 224139 456 891)) (Initial (Slot (L 224155 625 63) (L 224137 444 32))))))))));
(More (L 224204 650 965) (Slot (L 224203 639 3) (L 224187 460 86)) (More (L 224202 649 730) (Slot (L 224201 637 4) (L 224185 460 26)) (More (L 224200 649 92) (Slot (L 224199 635 5) (L 224183 459 253)) (More (L 224198 644 328) (Slot (L 224196 633 6) (L 224180 459 193)) (More (L 224195 643 546) (Slot (L 224194 631 7) (L 224178 459 133)) (More (L 224193 642 636) (Slot (L 224192 629 8) (L 224176 459 73)) (More (L 224191 641 447) (Slot (L 224190 627 9) (L 224174 456 892)) (Initial (Slot (L 224189 625 64) (L 224172 444 33))))))))));
(More (L 224238 650 966) (Slot (L 224237 639 4) (L 224221 460 87)) (More (L 224236 649 731) (Slot (L 224235 637 5) (L 224219 460 27)) (More (L 224234 649 93) (Slot (L 224233 635 6) (L 224217 459 254)) (More (L 224232 644 329) (Slot (L 224231 633 7) (L 224215 459 194)) (More (L 224230 643 547) (Slot (L 224229 631 8) (L 224213 459 134)) (More (L 224228 642 637) (Slot (L 224227 629 9) (L 224211 459 74)) (More (L 224226 641 448) (Slot (L 224225 627 10) (L 224208 456 893)) (Initial (Slot (L 224224 625 65) (L 224206 444 34))))))))));
(More (L 224271 650 967) (Slot (L 224270 639 5) (L 224254 460 88)) (More (L 224269 649 732) (Slot (L 224268 637 6) (L 224252 460 28)) (More (L 224267 649 94) (Slot (L 224266 635 7) (L 224250 459 255)) (More (L 224265 644 330) (Slot (L 224264 633 8) (L 224248 459 195)) (More (L 224263 643 548) (Slot (L 224262 631 9) (L 224246 459 135)) (More (L 224261 642 638) (Slot (L 224260 629 10) (L 224244 459 75)) (More (L 224259 641 449) (Slot (L 224258 627 11) (L 224242 456 894)) (Initial (Slot (L 224257 625 66) (L 224240 444 35))))))))));
(More (L 224303 650 968) (Slot (L 224302 639 6) (L 224287 460 89)) (More (L 224301 649 733) (Slot (L 224300 637 7) (L 224285 460 29)) (More (L 224299 649 95) (Slot (L 224298 635 8) (L 224283 459 256)) (More (L 224297 644 331) (Slot (L 224296 633 9) (L 224281 459 196)) (More (L 224295 643 549) (Slot (L 224294 631 10) (L 224279 459 136)) (More (L 224293 642 639) (Slot (L 224292 629 11) (L 224277 459 76)) (More (L 224291 641 450) (Slot (L 224290 627 12) (L 224275 456 895)) (Initial (Slot (L 224289 625 67) (L 224273 444 36))))))))))].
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
Definition ctrl:=[444;456;459;460;625;627;629;631;633;635;637;639;641;642;643;644;649;650]%nat.
Lemma cert : let f:=WbRobMask.cache ctrl in forallb (check f) routes=true.
Proof. vm_compute;reflexivity. Qed.
Lemma checked_route j : (j<6)%nat -> count (route j)=8%nat /\ check (WbRobMask.cache ctrl) (route j)=true.
Proof.
 intro J. split;[do 6 (destruct j;[reflexivity|]);lia|].
 exact (proj1 (forallb_forall _ _) cert _ (@nth_In _ j routes (Initial (Slot (L 0 0 0) (L 0 0 0))) J)).
Qed.
End NpcDeepLdIqTree.
