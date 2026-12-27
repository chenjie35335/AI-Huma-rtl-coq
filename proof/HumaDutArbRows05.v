From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows05.
Definition lines20 := [
  Path (L 36580 7 435) (L 36582 25 949) (L 36617 92 4) (L 36618 190 579);
  Path (L 36578 7 307) (L 36579 25 821) (L 36615 90 56) (L 36616 189 31);
  Path (L 36576 7 179) (L 36577 25 693) (L 36613 89 24) (L 36614 163 234);
  Path (L 36574 7 51) (L 36575 25 565) (L 36611 87 88) (L 36612 162 106);
  Path (L 36572 6 1342) (L 36573 25 437) (L 36608 86 56) (L 36610 161 160);
  Path (L 36570 6 1214) (L 36571 25 309) (L 36606 85 24) (L 36607 160 109);
  Path (L 36568 6 1086) (L 36569 25 181) (L 36604 83 88) (L 36605 156 1036);
  Path (L 36566 6 958) (L 36567 25 53) (L 36602 82 56) (L 36603 155 30);
  Path (L 36564 6 830) (L 36565 24 1054) (L 36600 81 24) (L 36601 133 64);
  Path (L 36562 6 702) (L 36563 24 926) (L 36598 79 88) (L 36599 130 795);
  Path (L 36559 6 574) (L 36561 24 798) (L 36596 78 56) (L 36597 129 372);
  Path (L 36557 6 446) (L 36558 24 670) (L 36594 77 24) (L 36595 123 919);
  Path (L 36555 6 318) (L 36556 24 542) (L 36592 75 88) (L 36593 121 223);
  Path (L 36553 6 190) (L 36554 24 414) (L 36590 74 56) (L 36591 118 226);
  Path (L 36551 6 62) (L 36552 24 286) (L 36588 73 24) (L 36589 114 408);
  Path (L 36549 5 1163) (L 36550 24 158) (L 36586 71 88) (L 36587 107 732);
  Path (L 36547 5 1035) (L 36548 24 30) (L 36584 70 56) (L 36585 103 985);
  Path (L 36545 5 907) (L 36546 23 931) (L 36583 69 58) (L 36583 69 58)].
Definition lines21 := [
  Path (L 36655 7 436) (L 36656 25 950) (L 36692 92 6) (L 36693 190 580);
  Path (L 36653 7 308) (L 36654 25 822) (L 36690 90 57) (L 36691 189 32);
  Path (L 36651 7 180) (L 36652 25 694) (L 36688 89 25) (L 36689 163 235);
  Path (L 36649 7 52) (L 36650 25 566) (L 36686 87 89) (L 36687 162 107);
  Path (L 36647 6 1343) (L 36648 25 438) (L 36684 86 57) (L 36685 161 161);
  Path (L 36645 6 1215) (L 36646 25 310) (L 36682 85 25) (L 36683 160 110);
  Path (L 36643 6 1087) (L 36644 25 182) (L 36680 83 89) (L 36681 157 0);
  Path (L 36641 6 959) (L 36642 25 54) (L 36678 82 57) (L 36679 155 31);
  Path (L 36639 6 831) (L 36640 24 1055) (L 36676 81 25) (L 36677 133 65);
  Path (L 36637 6 703) (L 36638 24 927) (L 36674 79 89) (L 36675 130 796);
  Path (L 36635 6 575) (L 36636 24 799) (L 36671 78 57) (L 36672 129 373);
  Path (L 36632 6 447) (L 36633 24 671) (L 36669 77 25) (L 36670 123 920);
  Path (L 36630 6 319) (L 36631 24 543) (L 36667 75 89) (L 36668 121 224);
  Path (L 36628 6 191) (L 36629 24 415) (L 36665 74 57) (L 36666 118 227);
  Path (L 36626 6 63) (L 36627 24 287) (L 36663 73 25) (L 36664 114 409);
  Path (L 36624 5 1164) (L 36625 24 159) (L 36660 71 89) (L 36661 107 733);
  Path (L 36622 5 1036) (L 36623 24 31) (L 36658 70 57) (L 36659 103 986);
  Path (L 36620 5 908) (L 36621 23 932) (L 36657 69 59) (L 36657 69 59)].
Definition lines22 := [
  Path (L 36731 7 437) (L 36732 25 951) (L 36767 92 8) (L 36769 190 581);
  Path (L 36729 7 309) (L 36730 25 823) (L 36765 90 58) (L 36766 189 33);
  Path (L 36727 7 181) (L 36728 25 695) (L 36763 89 26) (L 36764 163 236);
  Path (L 36725 7 53) (L 36726 25 567) (L 36761 87 90) (L 36762 162 108);
  Path (L 36723 6 1344) (L 36724 25 439) (L 36759 86 58) (L 36760 161 162);
  Path (L 36721 6 1216) (L 36722 25 311) (L 36757 85 26) (L 36758 160 111);
  Path (L 36718 6 1088) (L 36720 25 183) (L 36755 83 90) (L 36756 157 1);
  Path (L 36716 6 960) (L 36717 25 55) (L 36753 82 58) (L 36754 155 32);
  Path (L 36714 6 832) (L 36715 24 1056) (L 36751 81 26) (L 36752 133 66);
  Path (L 36712 6 704) (L 36713 24 928) (L 36749 79 90) (L 36750 130 797);
  Path (L 36710 6 576) (L 36711 24 800) (L 36746 78 58) (L 36748 129 374);
  Path (L 36708 6 448) (L 36709 24 672) (L 36744 77 26) (L 36745 123 921);
  Path (L 36706 6 320) (L 36707 24 544) (L 36742 75 90) (L 36743 121 225);
  Path (L 36704 6 192) (L 36705 24 416) (L 36740 74 58) (L 36741 118 228);
  Path (L 36702 6 64) (L 36703 24 288) (L 36738 73 26) (L 36739 114 410);
  Path (L 36700 5 1165) (L 36701 24 160) (L 36736 71 90) (L 36737 107 734);
  Path (L 36698 5 1037) (L 36699 24 32) (L 36734 70 58) (L 36735 103 987);
  Path (L 36696 5 909) (L 36697 23 933) (L 36733 69 60) (L 36733 69 60)].
Definition lines23 := [
  Path (L 36807 7 438) (L 36808 25 952) (L 36843 92 10) (L 36844 190 582);
  Path (L 36805 7 310) (L 36806 25 824) (L 36841 90 59) (L 36842 189 34);
  Path (L 36802 7 182) (L 36803 25 696) (L 36839 89 27) (L 36840 163 237);
  Path (L 36800 7 54) (L 36801 25 568) (L 36837 87 91) (L 36838 162 109);
  Path (L 36798 6 1345) (L 36799 25 440) (L 36835 86 59) (L 36836 161 163);
  Path (L 36796 6 1217) (L 36797 25 312) (L 36833 85 27) (L 36834 160 112);
  Path (L 36794 6 1089) (L 36795 25 184) (L 36830 83 91) (L 36831 157 2);
  Path (L 36792 6 961) (L 36793 25 56) (L 36828 82 59) (L 36829 155 33);
  Path (L 36790 6 833) (L 36791 24 1057) (L 36826 81 27) (L 36827 133 67);
  Path (L 36788 6 705) (L 36789 24 929) (L 36824 79 91) (L 36825 130 798);
  Path (L 36786 6 577) (L 36787 24 801) (L 36822 78 59) (L 36823 129 375);
  Path (L 36784 6 449) (L 36785 24 673) (L 36820 77 27) (L 36821 123 922);
  Path (L 36782 6 321) (L 36783 24 545) (L 36818 75 91) (L 36819 121 226);
  Path (L 36780 6 193) (L 36781 24 417) (L 36816 74 59) (L 36817 118 229);
  Path (L 36778 6 65) (L 36779 24 289) (L 36814 73 27) (L 36815 114 411);
  Path (L 36776 5 1166) (L 36777 24 161) (L 36812 71 91) (L 36813 107 735);
  Path (L 36774 5 1038) (L 36775 24 33) (L 36810 70 59) (L 36811 103 988);
  Path (L 36771 5 910) (L 36772 23 934) (L 36809 69 61) (L 36809 69 61)].
Local Lemma checked :
  ArbCheck.verified 20%nat lines20 /\
  ArbCheck.verified 21%nat lines21 /\
  ArbCheck.verified 22%nat lines22 /\
  ArbCheck.verified 23%nat lines23.
Proof.
  apply (ArbCheck.certify [
    false;false;false;false;false;true;true;true;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;true;true;true;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;true;true;true;false;true;true;true;false;true;true;true;
    false;true;true;true;false;true;true;true;false;true;true;false;true;false;false;false;
    false;false;false;false;false;false;false;true;false;false;false;true;false;false;false;false;
    false;false;true;false;false;false;true;false;false;true;false;true;false;false;false;false;
    false;true;true;false;false;true;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;true;true;true;false;false;
    true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;true;true]).
  vm_compute. reflexivity.
Qed.
Lemma cert20 : exists r, nth_error PrfUpdate.rows 20 = Some r /\ wiring 20 r lines20.
Proof. exact (proj1 checked). Qed.
Lemma cert21 : exists r, nth_error PrfUpdate.rows 21 = Some r /\ wiring 21 r lines21.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert22 : exists r, nth_error PrfUpdate.rows 22 = Some r /\ wiring 22 r lines22.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert23 : exists r, nth_error PrfUpdate.rows 23 = Some r /\ wiring 23 r lines23.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows05.
