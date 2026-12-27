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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExAlu HumaDutExAluTree HumaDutExAluLogic HumaDutExAluSelect
  HumaDutExAluDecode HumaDutExMulWinner.
From Huma Require Import HumaDutExAluDecodeBus HumaDutExAluCore HumaDutExAluRows0
  HumaDutExAluUnit0 HumaDutExAluControl0.
From Huma Require Import HumaDutExAluDecoderCheck.
Module ExAluDecoder0.
Import ExAluDecode ExAluDecodeBus.
Definition spec0 := Spec (L 236569 849 597) (L 236570 849 598) (L 236575 849 603) (L 236573 849 601) (L 236582 849 610).
Definition n53583 := Eq (L 53583 7 595) Uop 1.
Definition n53586 := Eq (L 53586 7 569) Function3 0.
Definition n53588 := Eq (L 53588 7 571) Function3 2.
Definition n53602 := Eq (L 53602 7 583) Function7 16.
Definition n53585 := Neg (L 53585 7 567) (Input Immediate).
Definition n53603 := Gate (L 53603 25 1082) true n53602 n53585.
Definition n53652 := Gate (L 53652 93 112) true n53588 n53603.
Definition n53653 := Gate (L 53653 103 1113) false n53586 n53652.
Definition n53590 := Eq (L 53590 7 573) Function3 4.
Definition n53654 := Gate (L 53654 93 113) true n53590 n53603.
Definition n53655 := Gate (L 53655 107 852) false n53653 n53654.
Definition n53593 := Eq (L 53593 7 575) Function3 6.
Definition n53656 := Gate (L 53656 93 114) true n53593 n53603.
Definition n53657 := Gate (L 53657 114 522) false n53655 n53656.
Definition n53584 := Eq (L 53584 7 596) Uop 16.
Definition n53733 := Neg (L 53733 26 32) n53584.
Definition n53658 := Gate (L 53658 25 1062) true n53586 (Input Alternate).
Definition n53659 := Gate (L 53659 93 100) true n53658 n53585.
Definition n53684 := Gate (L 53684 25 1066) false n53590 n53593.
Definition n53660 := Gate (L 53660 93 115) true n53603 n53684.
Definition n53661 := Gate (L 53661 25 1065) false n53588 n53593.
Definition n53662 := Gate (L 53662 93 116) true n53603 n53661.
Definition n53611 := Eq (L 53611 7 584) Function7 5.
Definition n53604 := Gate (L 53604 25 1083) true n53611 n53585.
Definition n53674 := Gate (L 53674 93 119) false n53603 n53604.
Definition n53670 := Neg (L 53670 103 1115) n53674.
Definition n53663 := Gate (L 53663 107 853) true n53588 n53670.
Definition n53589 := Eq (L 53589 7 572) Function3 3.
Definition n53664 := Neg (L 53664 93 118) n53604.
Definition n53665 := Gate (L 53665 103 1114) true n53589 n53664.
Definition n53594 := Eq (L 53594 7 576) Function3 7.
Definition n53650 := Eq (L 53650 7 586) Function7 4.
Definition n53605 := Gate (L 53605 25 1085) true n53650 n53585.
Definition n53666 := Gate (L 53666 93 124) false n53604 n53605.
Definition n53667 := Neg (L 53667 103 1117) n53666.
Definition n53668 := Gate (L 53668 107 856) true n53594 n53667.
Definition n53587 := Eq (L 53587 7 570) Function3 1.
Definition n53596 := Eq (L 53596 7 578) Function7 36.
Definition n53608 := Gate (L 53608 25 1070) true n53587 n53596.
Definition n53669 := Gate (L 53669 114 525) false n53668 n53608.
Definition n53671 := Gate (L 53671 107 854) true n53593 n53670.
Definition n53597 := Eq (L 53597 7 579) Function7 20.
Definition n53609 := Gate (L 53609 25 1072) true n53587 n53597.
Definition n53673 := Gate (L 53673 114 523) false n53671 n53609.
Definition n53675 := Gate (L 53675 103 1116) false n53674 n53605.
Definition n53676 := Neg (L 53676 107 855) n53675.
Definition n53677 := Gate (L 53677 114 524) true n53590 n53676.
Definition n53598 := Eq (L 53598 7 580) Function7 52.
Definition n53610 := Gate (L 53610 25 1075) true n53587 n53598.
Definition n53678 := Gate (L 53678 118 340) false n53677 n53610.
Definition n53600 := Eq (L 53600 7 582) Function7 32.
Definition n53601 := Gate (L 53601 25 1081) true n53600 n53585.
Definition n53688 := Gate (L 53688 25 1067) false n53593 n53594.
Definition n53679 := Gate (L 53679 93 104) false n53688 n53590.
Definition n53680 := Gate (L 53680 103 1099) true n53601 n53679.
Definition n53681 := Gate (L 53681 107 847) false n53680 n53608.
Definition n53682 := Gate (L 53682 93 105) false n53608 n53609.
Definition n53683 := Gate (L 53683 103 1100) false n53682 n53610.
Definition n53591 := Eq (L 53591 7 574) Function3 5.
Definition n53685 := Gate (L 53685 93 103) false n53684 n53591.
Definition n53686 := Gate (L 53686 103 1098) false n53685 n53594.
Definition n53687 := Gate (L 53687 107 846) true n53604 n53686.
Definition n53689 := Gate (L 53689 93 120) true n53604 n53688.
Definition n53690 := Gate (L 53690 25 1068) false n53591 n53594.
Definition n53691 := Gate (L 53691 93 121) true n53604 n53690.
Definition n53595 := Eq (L 53595 7 577) Function7 0.
Definition n53606 := Gate (L 53606 25 1069) true n53587 n53595.
Definition n53599 := Eq (L 53599 7 581) Function7 48.
Definition n53613 := Gate (L 53613 25 1078) true n53587 n53599.
Definition n53607 := Gate (L 53607 93 108) true n53613 n53585.
Definition n53696 := Gate (L 53696 103 1103) false n53606 n53607.
Definition n53633 := Gate (L 53633 7 585) true (Input Alternate) (Input Immediate).
Definition n53634 := Gate (L 53634 93 111) false n53601 n53633.
Definition n53635 := Gate (L 53635 103 1112) false n53634 n53599.
Definition n53636 := Gate (L 53636 107 851) false n53635 n53596.
Definition n53637 := Gate (L 53637 25 1077) true n53598 (Input Immediate).
Definition n53638 := Gate (L 53638 114 521) false n53636 n53637.
Definition n53639 := Gate (L 53639 25 1074) true n53597 (Input Immediate).
Definition n53640 := Gate (L 53640 118 338) false n53638 n53639.
Definition n53641 := Gate (L 53641 121 334) false n53640 n53604.
Definition n53642 := Neg (L 53642 123 1029) n53641.
Definition n53643 := Gate (L 53643 129 481) true n53591 n53642.
Definition n53692 := Gate (L 53692 130 904) false n53696 n53643.
Definition n53615 := Gate (L 53615 25 1079) false n53599 n53596.
Definition n53616 := Gate (L 53616 93 110) false n53615 n53598.
Definition n53618 := Gate (L 53618 103 1111) false n53616 n53597.
Definition n53619 := Neg (L 53619 107 850) n53618.
Definition n53620 := Gate (L 53620 114 520) true n53633 n53619.
Definition n53621 := Gate (L 53621 118 337) false n53601 n53620.
Definition n53622 := Gate (L 53622 121 333) true n53591 n53621.
Definition n53693 := Gate (L 53693 133 173) false n53692 n53622.
Definition n53623 := Gate (L 53623 25 1080) true n53591 n53599.
Definition n53694 := Gate (L 53694 155 139) false n53693 n53623.
Definition n53648 := Gate (L 53648 7 568) true (Input WordForm) (Input Immediate).
Definition n53649 := Gate (L 53649 25 1063) true n53648 n53587.
Definition n53651 := Gate (L 53651 93 101) true n53649 n53650.
Definition n53695 := Gate (L 53695 157 108) false n53694 n53651.
Definition n53697 := Gate (L 53697 107 848) false n53696 n53651.
Definition n53727 := Gate (L 53727 103 1104) false n53607 n53623.
Definition n53624 := Gate (L 53624 25 1071) true n53591 n53596.
Definition n53698 := Gate (L 53698 93 125) true n53590 n53605.
Definition n53699 := Gate (L 53699 93 126) true n53594 n53605.
Definition n53614 := Gate (L 53614 93 109) true n53613 (Input Immediate).
Definition n53701 := Free (L 53701 7 589).
Definition n53702 := Gate (L 53702 103 1105) true n53614 n53701.
Definition n53703 := Free (L 53703 7 590).
Definition n53704 := Gate (L 53704 103 1106) true n53614 n53703.
Definition n53705 := Free (L 53705 7 591).
Definition n53706 := Gate (L 53706 103 1107) true n53614 n53705.
Definition n53707 := Free (L 53707 7 592).
Definition n53708 := Gate (L 53708 103 1108) true n53614 n53707.
Definition n53709 := Free (L 53709 7 593).
Definition n53710 := Gate (L 53710 103 1109) true n53614 n53709.
Definition n53625 := Gate (L 53625 25 1076) true n53591 n53598.
Definition n53626 := Gate (L 53626 93 107) true n53625 (Input Immediate).
Definition n53627 := Free (L 53627 7 587).
Definition n53628 := Gate (L 53628 103 1102) true n53626 n53627.
Definition n53629 := Gate (L 53629 25 1073) true n53591 n53597.
Definition n53630 := Gate (L 53630 93 106) true n53629 (Input Immediate).
Definition n53631 := Free (L 53631 7 588).
Definition n53632 := Gate (L 53632 103 1101) true n53630 n53631.
Definition n53612 := Gate (L 53612 25 1084) true n53587 n53611.
Definition n53711 := Gate (L 53711 93 122) true n53588 n53604.
Definition n53712 := Gate (L 53712 93 123) true n53589 n53604.
Definition n53644 := Gate (L 53644 25 1061) true (Input WordForm) n53585.
Definition n53645 := Gate (L 53645 93 99) true n53644 n53650.
Definition n53646 := Gate (L 53646 103 1095) true n53645 n53586.
Definition n53713 := Neg (L 53713 107 842) n53646.
Definition n53714 := Gate (L 53714 114 518) true (Input WordForm) n53713.
Definition n53729 := Neg (L 53729 103 1096) n53651.
Definition n53715 := Gate (L 53715 118 336) true n53714 n53729.
Definition n53716 := Gate (L 53716 25 1064) false n53588 n53590.
Definition n53717 := Gate (L 53717 93 102) false n53716 n53593.
Definition n53718 := Gate (L 53718 103 1097) true n53603 n53717.
Definition n53719 := Neg (L 53719 107 845) n53718.
Definition n53720 := Gate (L 53720 121 332) true n53715 n53719.
Definition n53721 := Gate (L 53721 107 843) false n53646 n53651.
Definition n53722 := Gate (L 53722 93 117) true (Input WordForm) n53603.
Definition n53723 := Gate (L 53723 114 519) false n53721 n53722.
Definition n53724 := Gate (L 53724 130 905) true (Input WordForm) n53643.
Definition n53725 := Gate (L 53725 133 174) false n53723 n53724.
Definition n53726 := Gate (L 53726 123 1028) true (Input WordForm) n53622.
Definition n53728 := Gate (L 53728 107 849) true (Input WordForm) n53727.
Definition n53731 := Gate (L 53731 107 844) true (Input WordForm) n53729.
Definition n53732 := Gate (L 53732 103 1110) true (Input WordForm) n53614.
Definition circuit := Cone spec0 n53583 n53657 n53733
  (Join (Join (Join (Cell n53659) (Cell n53660)) (Join (Cell n53662) (Cell n53663))) (Join (Join (Join (Join (Join (Cell n53665) (Cell n53669)) (Join (Cell n53673) (Cell n53678))) (Join (Join (Cell n53681) (Cell n53683)) (Join (Cell n53687) (Cell n53689)))) (Join (Join (Join (Cell n53691) (Cell n53695)) (Join (Cell n53697) (Cell n53727))) (Join (Join (Cell n53622) (Cell n53624)) (Join (Cell n53698) (Cell n53699))))) (Join (Join (Join (Join (Cell n53702) (Cell n53704)) (Join (Cell n53706) (Cell n53708))) (Join (Join (Cell n53710) (Cell n53628)) (Join (Cell n53632) (Cell n53612)))) (Join (Join (Join (Cell n53711) (Cell n53712)) (Join (Cell n53720) (Cell n53725))) (Join (Join (Cell n53726) (Cell n53728)) (Join (Cell n53731) (Cell n53732))))))).
Lemma wiring : connected u0 (L 327209 118 339) circuit.
Proof.
  apply (ExAluDecoderCheck.connected_ok
    (List.repeat false 7 ++
     List.repeat true 1 ++
     List.repeat false 17 ++
     List.repeat true 2 ++
     List.repeat false 66 ++
     List.repeat true 1 ++
     List.repeat false 9 ++
     List.repeat true 1 ++
     List.repeat false 3 ++
     List.repeat true 1 ++
     List.repeat false 6 ++
     List.repeat true 1 ++
     List.repeat false 3 ++
     List.repeat true 1 ++
     List.repeat false 2 ++
     List.repeat true 1 ++
     List.repeat false 1 ++
     List.repeat true 1 ++
     List.repeat false 5 ++
     List.repeat true 2 ++
     List.repeat false 2 ++
     List.repeat true 1 ++
     List.repeat false 21 ++
     List.repeat true 1 ++
     List.repeat false 1 ++
     List.repeat true 1)).
  - intro f;destruct f;vm_compute;repeat constructor;discriminate.
  - vm_compute;reflexivity.
  - vm_compute;repeat constructor;discriminate.
Qed.
Lemma truth : table circuit.
Proof. intros st c; destruct c;vm_compute;repeat constructor. Qed.
Lemma decoded d st c : observed d st -> issued st u0 circuit c -> ExAluCore.controls st tree0 u0 c.
Proof.
  intros H I. exact (ExAluControl0.controls _ _ _ H (decode _ _ _ _ _ _ H wiring truth I)).
Qed.
End ExAluDecoder0.
