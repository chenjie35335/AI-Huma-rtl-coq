From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows02.
Definition lines8 := [
  Path (L 35668 7 423) (L 35669 25 937) (L 35704 91 84) (L 35705 190 567);
  Path (L 35666 7 295) (L 35667 25 809) (L 35702 90 44) (L 35703 189 19);
  Path (L 35664 7 167) (L 35665 25 681) (L 35700 89 12) (L 35701 163 222);
  Path (L 35662 7 39) (L 35663 25 553) (L 35698 87 76) (L 35699 162 94);
  Path (L 35660 6 1330) (L 35661 25 425) (L 35696 86 44) (L 35697 161 148);
  Path (L 35658 6 1202) (L 35659 25 297) (L 35694 85 12) (L 35695 160 97);
  Path (L 35656 6 1074) (L 35657 25 169) (L 35692 83 76) (L 35693 156 1024);
  Path (L 35654 6 946) (L 35655 25 41) (L 35690 82 44) (L 35691 155 18);
  Path (L 35652 6 818) (L 35653 24 1042) (L 35688 81 12) (L 35689 133 52);
  Path (L 35649 6 690) (L 35651 24 914) (L 35686 79 76) (L 35687 130 783);
  Path (L 35647 6 562) (L 35648 24 786) (L 35684 78 44) (L 35685 129 360);
  Path (L 35645 6 434) (L 35646 24 658) (L 35682 77 12) (L 35683 123 907);
  Path (L 35643 6 306) (L 35644 24 530) (L 35680 75 76) (L 35681 121 211);
  Path (L 35641 6 178) (L 35642 24 402) (L 35677 74 44) (L 35679 118 214);
  Path (L 35638 6 50) (L 35640 24 274) (L 35675 73 12) (L 35676 114 396);
  Path (L 35636 5 1151) (L 35637 24 146) (L 35673 71 76) (L 35674 107 720);
  Path (L 35634 5 1023) (L 35635 24 18) (L 35671 70 44) (L 35672 103 973);
  Path (L 35632 5 895) (L 35633 23 919) (L 35670 69 46) (L 35670 69 46)].
Definition lines9 := [
  Path (L 35743 7 424) (L 35744 25 938) (L 35779 91 86) (L 35780 190 568);
  Path (L 35741 7 296) (L 35742 25 810) (L 35777 90 45) (L 35778 189 20);
  Path (L 35739 7 168) (L 35740 25 682) (L 35775 89 13) (L 35776 163 223);
  Path (L 35737 7 40) (L 35738 25 554) (L 35773 87 77) (L 35774 162 95);
  Path (L 35735 6 1331) (L 35736 25 426) (L 35771 86 45) (L 35772 161 149);
  Path (L 35732 6 1203) (L 35733 25 298) (L 35769 85 13) (L 35770 160 98);
  Path (L 35730 6 1075) (L 35731 25 170) (L 35767 83 77) (L 35768 156 1025);
  Path (L 35728 6 947) (L 35729 25 42) (L 35765 82 45) (L 35766 155 19);
  Path (L 35726 6 819) (L 35727 24 1043) (L 35763 81 13) (L 35764 133 53);
  Path (L 35724 6 691) (L 35725 24 915) (L 35760 79 77) (L 35761 130 784);
  Path (L 35722 6 563) (L 35723 24 787) (L 35758 78 45) (L 35759 129 361);
  Path (L 35720 6 435) (L 35721 24 659) (L 35756 77 13) (L 35757 123 908);
  Path (L 35718 6 307) (L 35719 24 531) (L 35754 75 77) (L 35755 121 212);
  Path (L 35716 6 179) (L 35717 24 403) (L 35752 74 45) (L 35753 118 215);
  Path (L 35714 6 51) (L 35715 24 275) (L 35750 73 13) (L 35751 114 397);
  Path (L 35712 5 1152) (L 35713 24 147) (L 35748 71 77) (L 35749 107 721);
  Path (L 35710 5 1024) (L 35711 24 19) (L 35746 70 45) (L 35747 103 974);
  Path (L 35708 5 896) (L 35709 23 920) (L 35745 69 47) (L 35745 69 47)].
Definition lines10 := [
  Path (L 35817 7 425) (L 35819 25 939) (L 35854 91 88) (L 35855 190 569);
  Path (L 35815 7 297) (L 35816 25 811) (L 35852 90 46) (L 35853 189 21);
  Path (L 35813 7 169) (L 35814 25 683) (L 35850 89 14) (L 35851 163 224);
  Path (L 35811 7 41) (L 35812 25 555) (L 35848 87 78) (L 35849 162 96);
  Path (L 35809 6 1332) (L 35810 25 427) (L 35845 86 46) (L 35847 161 150);
  Path (L 35807 6 1204) (L 35808 25 299) (L 35843 85 14) (L 35844 160 99);
  Path (L 35805 6 1076) (L 35806 25 171) (L 35841 83 78) (L 35842 156 1026);
  Path (L 35803 6 948) (L 35804 25 43) (L 35839 82 46) (L 35840 155 20);
  Path (L 35801 6 820) (L 35802 24 1044) (L 35837 81 14) (L 35838 133 54);
  Path (L 35799 6 692) (L 35800 24 916) (L 35835 79 78) (L 35836 130 785);
  Path (L 35797 6 564) (L 35798 24 788) (L 35833 78 46) (L 35834 129 362);
  Path (L 35795 6 436) (L 35796 24 660) (L 35831 77 14) (L 35832 123 909);
  Path (L 35793 6 308) (L 35794 24 532) (L 35829 75 78) (L 35830 121 213);
  Path (L 35791 6 180) (L 35792 24 404) (L 35827 74 46) (L 35828 118 216);
  Path (L 35789 6 52) (L 35790 24 276) (L 35825 73 14) (L 35826 114 398);
  Path (L 35786 5 1153) (L 35788 24 148) (L 35823 71 78) (L 35824 107 722);
  Path (L 35784 5 1025) (L 35785 24 20) (L 35821 70 46) (L 35822 103 975);
  Path (L 35782 5 897) (L 35783 23 921) (L 35820 69 48) (L 35820 69 48)].
Definition lines11 := [
  Path (L 35892 7 426) (L 35893 25 940) (L 35930 91 90) (L 35931 190 570);
  Path (L 35890 7 298) (L 35891 25 812) (L 35928 90 47) (L 35929 189 22);
  Path (L 35888 7 170) (L 35889 25 684) (L 35926 89 15) (L 35927 163 225);
  Path (L 35886 7 42) (L 35887 25 556) (L 35924 87 79) (L 35925 162 97);
  Path (L 35884 6 1333) (L 35885 25 428) (L 35922 86 47) (L 35923 161 151);
  Path (L 35882 6 1205) (L 35883 25 300) (L 35918 85 15) (L 35919 160 100);
  Path (L 35880 6 1077) (L 35881 25 172) (L 35916 83 79) (L 35917 156 1027);
  Path (L 35878 6 949) (L 35879 25 44) (L 35914 82 47) (L 35915 155 21);
  Path (L 35876 6 821) (L 35877 24 1045) (L 35912 81 15) (L 35913 133 55);
  Path (L 35874 6 693) (L 35875 24 917) (L 35910 79 79) (L 35911 130 786);
  Path (L 35872 6 565) (L 35873 24 789) (L 35908 78 47) (L 35909 129 363);
  Path (L 35869 6 437) (L 35870 24 661) (L 35906 77 15) (L 35907 123 910);
  Path (L 35867 6 309) (L 35868 24 533) (L 35904 75 79) (L 35905 121 214);
  Path (L 35865 6 181) (L 35866 24 405) (L 35902 74 47) (L 35903 118 217);
  Path (L 35863 6 53) (L 35864 24 277) (L 35900 73 15) (L 35901 114 399);
  Path (L 35861 5 1154) (L 35862 24 149) (L 35897 71 79) (L 35898 107 723);
  Path (L 35859 5 1026) (L 35860 24 21) (L 35895 70 47) (L 35896 103 976);
  Path (L 35857 5 898) (L 35858 23 922) (L 35894 69 49) (L 35894 69 49)].
Local Lemma checked :
  ArbCheck.verified 8%nat lines8 /\
  ArbCheck.verified 9%nat lines9 /\
  ArbCheck.verified 10%nat lines10 /\
  ArbCheck.verified 11%nat lines11.
Proof.
  apply (ArbCheck.certify [
    false;false;false;false;false;true;true;true;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;true;true;true;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;true;true;true;false;true;true;true;false;true;true;true;
    false;true;true;true;false;true;true;true;false;true;true;true;false;false;false;false;
    false;false;false;false;false;false;false;true;false;false;false;true;false;false;false;false;
    false;false;true;false;false;false;true;false;false;true;false;true;false;false;false;false;
    false;true;true;false;false;true;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;true;true;false;false;false;
    true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;true;true]).
  vm_compute. reflexivity.
Qed.
Lemma cert8 : exists r, nth_error PrfUpdate.rows 8 = Some r /\ wiring 8 r lines8.
Proof. exact (proj1 checked). Qed.
Lemma cert9 : exists r, nth_error PrfUpdate.rows 9 = Some r /\ wiring 9 r lines9.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert10 : exists r, nth_error PrfUpdate.rows 10 = Some r /\ wiring 10 r lines10.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert11 : exists r, nth_error PrfUpdate.rows 11 = Some r /\ wiring 11 r lines11.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows02.
