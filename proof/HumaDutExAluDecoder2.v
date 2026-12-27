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
From Huma Require Import HumaDutExAluDecodeBus HumaDutExAluCore HumaDutExAluRows2
  HumaDutExAluUnit2 HumaDutExAluControl2.
From Huma Require Import HumaDutExAluDecoderCheck.
Module ExAluDecoder2.
Import ExAluDecode ExAluDecodeBus.
Definition spec2 := Spec (L 236801 849 829) (L 236802 849 830) (L 236807 849 835) (L 236805 849 833) (L 236814 849 842).
Definition n54561 := Eq (L 54561 7 673) Uop 1.
Definition n54565 := Eq (L 54565 7 647) Function3 0.
Definition n54567 := Eq (L 54567 7 649) Function3 2.
Definition n54580 := Eq (L 54580 7 661) Function7 16.
Definition n54563 := Neg (L 54563 7 645) (Input Immediate).
Definition n54581 := Gate (L 54581 27 56) true n54580 n54563.
Definition n54631 := Gate (L 54631 93 184) true n54567 n54581.
Definition n54632 := Gate (L 54632 103 1170) false n54565 n54631.
Definition n54569 := Eq (L 54569 7 651) Function3 4.
Definition n54633 := Gate (L 54633 93 185) true n54569 n54581.
Definition n54634 := Gate (L 54634 107 885) false n54632 n54633.
Definition n54571 := Eq (L 54571 7 653) Function3 6.
Definition n54635 := Gate (L 54635 93 186) true n54571 n54581.
Definition n54636 := Gate (L 54636 114 541) false n54634 n54635.
Definition n54562 := Eq (L 54562 7 674) Uop 16.
Definition n54714 := Neg (L 54714 28 32) n54562.
Definition n54637 := Gate (L 54637 27 36) true n54565 (Input Alternate).
Definition n54638 := Gate (L 54638 93 172) true n54637 n54563.
Definition n54665 := Gate (L 54665 27 40) false n54569 n54571.
Definition n54640 := Gate (L 54640 93 187) true n54581 n54665.
Definition n54641 := Gate (L 54641 27 39) false n54567 n54571.
Definition n54642 := Gate (L 54642 93 188) true n54581 n54641.
Definition n54590 := Eq (L 54590 7 662) Function7 5.
Definition n54582 := Gate (L 54582 27 57) true n54590 n54563.
Definition n54654 := Gate (L 54654 93 191) false n54581 n54582.
Definition n54651 := Neg (L 54651 103 1172) n54654.
Definition n54643 := Gate (L 54643 107 886) true n54567 n54651.
Definition n54568 := Eq (L 54568 7 650) Function3 3.
Definition n54644 := Neg (L 54644 93 190) n54582.
Definition n54645 := Gate (L 54645 103 1171) true n54568 n54644.
Definition n54572 := Eq (L 54572 7 654) Function3 7.
Definition n54629 := Eq (L 54629 7 664) Function7 4.
Definition n54584 := Gate (L 54584 27 59) true n54629 n54563.
Definition n54646 := Gate (L 54646 93 196) false n54582 n54584.
Definition n54648 := Neg (L 54648 103 1174) n54646.
Definition n54649 := Gate (L 54649 107 889) true n54572 n54648.
Definition n54566 := Eq (L 54566 7 648) Function3 1.
Definition n54574 := Eq (L 54574 7 656) Function7 36.
Definition n54587 := Gate (L 54587 27 44) true n54566 n54574.
Definition n54650 := Gate (L 54650 114 544) false n54649 n54587.
Definition n54652 := Gate (L 54652 107 887) true n54571 n54651.
Definition n54575 := Eq (L 54575 7 657) Function7 20.
Definition n54588 := Gate (L 54588 27 46) true n54566 n54575.
Definition n54653 := Gate (L 54653 114 542) false n54652 n54588.
Definition n54655 := Gate (L 54655 103 1173) false n54654 n54584.
Definition n54656 := Neg (L 54656 107 888) n54655.
Definition n54658 := Gate (L 54658 114 543) true n54569 n54656.
Definition n54576 := Eq (L 54576 7 658) Function7 52.
Definition n54589 := Gate (L 54589 27 49) true n54566 n54576.
Definition n54659 := Gate (L 54659 118 353) false n54658 n54589.
Definition n54578 := Eq (L 54578 7 660) Function7 32.
Definition n54579 := Gate (L 54579 27 55) true n54578 n54563.
Definition n54669 := Gate (L 54669 27 41) false n54571 n54572.
Definition n54660 := Gate (L 54660 93 176) false n54669 n54569.
Definition n54661 := Gate (L 54661 103 1156) true n54579 n54660.
Definition n54662 := Gate (L 54662 107 880) false n54661 n54587.
Definition n54663 := Gate (L 54663 93 177) false n54587 n54588.
Definition n54664 := Gate (L 54664 103 1157) false n54663 n54589.
Definition n54570 := Eq (L 54570 7 652) Function3 5.
Definition n54666 := Gate (L 54666 93 175) false n54665 n54570.
Definition n54667 := Gate (L 54667 103 1155) false n54666 n54572.
Definition n54668 := Gate (L 54668 107 879) true n54582 n54667.
Definition n54670 := Gate (L 54670 93 192) true n54582 n54669.
Definition n54671 := Gate (L 54671 27 42) false n54570 n54572.
Definition n54672 := Gate (L 54672 93 193) true n54582 n54671.
Definition n54573 := Eq (L 54573 7 655) Function7 0.
Definition n54585 := Gate (L 54585 27 43) true n54566 n54573.
Definition n54577 := Eq (L 54577 7 659) Function7 48.
Definition n54592 := Gate (L 54592 27 52) true n54566 n54577.
Definition n54586 := Gate (L 54586 93 180) true n54592 n54563.
Definition n54678 := Gate (L 54678 103 1160) false n54585 n54586.
Definition n54612 := Gate (L 54612 7 663) true (Input Alternate) (Input Immediate).
Definition n54613 := Gate (L 54613 93 183) false n54579 n54612.
Definition n54614 := Gate (L 54614 103 1169) false n54613 n54577.
Definition n54615 := Gate (L 54615 107 884) false n54614 n54574.
Definition n54616 := Gate (L 54616 27 51) true n54576 (Input Immediate).
Definition n54617 := Gate (L 54617 114 540) false n54615 n54616.
Definition n54618 := Gate (L 54618 27 48) true n54575 (Input Immediate).
Definition n54619 := Gate (L 54619 118 351) false n54617 n54618.
Definition n54620 := Gate (L 54620 121 342) false n54619 n54582.
Definition n54622 := Neg (L 54622 123 1035) n54620.
Definition n54623 := Gate (L 54623 129 485) true n54570 n54622.
Definition n54673 := Gate (L 54673 130 910) false n54678 n54623.
Definition n54594 := Gate (L 54594 27 53) false n54577 n54574.
Definition n54595 := Gate (L 54595 93 182) false n54594 n54576.
Definition n54596 := Gate (L 54596 103 1168) false n54595 n54575.
Definition n54597 := Neg (L 54597 107 883) n54596.
Definition n54598 := Gate (L 54598 114 539) true n54612 n54597.
Definition n54599 := Gate (L 54599 118 350) false n54579 n54598.
Definition n54601 := Gate (L 54601 121 341) true n54570 n54599.
Definition n54674 := Gate (L 54674 133 179) false n54673 n54601.
Definition n54602 := Gate (L 54602 27 54) true n54570 n54577.
Definition n54675 := Gate (L 54675 155 143) false n54674 n54602.
Definition n54627 := Gate (L 54627 7 646) true (Input WordForm) (Input Immediate).
Definition n54628 := Gate (L 54628 27 37) true n54627 n54566.
Definition n54630 := Gate (L 54630 93 173) true n54628 n54629.
Definition n54677 := Gate (L 54677 157 112) false n54675 n54630.
Definition n54679 := Gate (L 54679 107 881) false n54678 n54630.
Definition n54709 := Gate (L 54709 103 1161) false n54586 n54602.
Definition n54603 := Gate (L 54603 27 45) true n54570 n54574.
Definition n54680 := Gate (L 54680 93 197) true n54569 n54584.
Definition n54681 := Gate (L 54681 93 198) true n54572 n54584.
Definition n54593 := Gate (L 54593 93 181) true n54592 (Input Immediate).
Definition n54682 := Free (L 54682 7 667).
Definition n54683 := Gate (L 54683 103 1162) true n54593 n54682.
Definition n54684 := Free (L 54684 7 668).
Definition n54685 := Gate (L 54685 103 1163) true n54593 n54684.
Definition n54686 := Free (L 54686 7 669).
Definition n54687 := Gate (L 54687 103 1164) true n54593 n54686.
Definition n54688 := Free (L 54688 7 670).
Definition n54689 := Gate (L 54689 103 1165) true n54593 n54688.
Definition n54690 := Free (L 54690 7 671).
Definition n54691 := Gate (L 54691 103 1166) true n54593 n54690.
Definition n54604 := Gate (L 54604 27 50) true n54570 n54576.
Definition n54605 := Gate (L 54605 93 179) true n54604 (Input Immediate).
Definition n54606 := Free (L 54606 7 665).
Definition n54607 := Gate (L 54607 103 1159) true n54605 n54606.
Definition n54608 := Gate (L 54608 27 47) true n54570 n54575.
Definition n54609 := Gate (L 54609 93 178) true n54608 (Input Immediate).
Definition n54610 := Free (L 54610 7 666).
Definition n54611 := Gate (L 54611 103 1158) true n54609 n54610.
Definition n54591 := Gate (L 54591 27 58) true n54566 n54590.
Definition n54692 := Gate (L 54692 93 194) true n54567 n54582.
Definition n54693 := Gate (L 54693 93 195) true n54568 n54582.
Definition n54624 := Gate (L 54624 27 35) true (Input WordForm) n54563.
Definition n54625 := Gate (L 54625 93 171) true n54624 n54629.
Definition n54626 := Gate (L 54626 103 1152) true n54625 n54565.
Definition n54694 := Neg (L 54694 107 875) n54626.
Definition n54695 := Gate (L 54695 114 537) true (Input WordForm) n54694.
Definition n54711 := Neg (L 54711 103 1153) n54630.
Definition n54697 := Gate (L 54697 118 349) true n54695 n54711.
Definition n54698 := Gate (L 54698 27 38) false n54567 n54569.
Definition n54699 := Gate (L 54699 93 174) false n54698 n54571.
Definition n54700 := Gate (L 54700 103 1154) true n54581 n54699.
Definition n54701 := Neg (L 54701 107 878) n54700.
Definition n54702 := Gate (L 54702 121 340) true n54697 n54701.
Definition n54703 := Gate (L 54703 107 876) false n54626 n54630.
Definition n54704 := Gate (L 54704 93 189) true (Input WordForm) n54581.
Definition n54705 := Gate (L 54705 114 538) false n54703 n54704.
Definition n54706 := Gate (L 54706 130 911) true (Input WordForm) n54623.
Definition n54707 := Gate (L 54707 133 180) false n54705 n54706.
Definition n54708 := Gate (L 54708 123 1034) true (Input WordForm) n54601.
Definition n54710 := Gate (L 54710 107 882) true (Input WordForm) n54709.
Definition n54712 := Gate (L 54712 107 877) true (Input WordForm) n54711.
Definition n54713 := Gate (L 54713 103 1167) true (Input WordForm) n54593.
Definition circuit := Cone spec2 n54561 n54636 n54714
  (Join (Join (Join (Cell n54638) (Cell n54640)) (Join (Cell n54642) (Cell n54643))) (Join (Join (Join (Join (Join (Cell n54645) (Cell n54650)) (Join (Cell n54653) (Cell n54659))) (Join (Join (Cell n54662) (Cell n54664)) (Join (Cell n54668) (Cell n54670)))) (Join (Join (Join (Cell n54672) (Cell n54677)) (Join (Cell n54679) (Cell n54709))) (Join (Join (Cell n54601) (Cell n54603)) (Join (Cell n54680) (Cell n54681))))) (Join (Join (Join (Join (Cell n54683) (Cell n54685)) (Join (Cell n54687) (Cell n54689))) (Join (Join (Cell n54691) (Cell n54607)) (Join (Cell n54611) (Cell n54591)))) (Join (Join (Join (Cell n54692) (Cell n54693)) (Join (Cell n54702) (Cell n54707))) (Join (Join (Cell n54708) (Cell n54710)) (Join (Cell n54712) (Cell n54713))))))).
Lemma wiring : connected u2 (L 326306 118 352) circuit.
Proof.
  apply (ExAluDecoderCheck.connected_ok
    (List.repeat false 7 ++
     List.repeat true 1 ++
     List.repeat false 19 ++
     List.repeat true 2 ++
     List.repeat false 64 ++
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
Lemma decoded d st c : observed d st -> issued st u2 circuit c -> ExAluCore.controls st tree2 u2 c.
Proof.
  intros H I. exact (ExAluControl2.controls _ _ _ H (decode _ _ _ _ _ _ H wiring truth I)).
Qed.
End ExAluDecoder2.
