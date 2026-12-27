From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows22.
Definition lines88 := [
  Path (L 41708 7 503) (L 41709 25 1017) (L 41745 93 17) (L 41746 190 647);
  Path (L 41706 7 375) (L 41707 25 889) (L 41743 91 28) (L 41744 189 99);
  Path (L 41704 7 247) (L 41705 25 761) (L 41741 89 92) (L 41742 163 302);
  Path (L 41702 7 119) (L 41703 25 633) (L 41738 88 60) (L 41740 162 174);
  Path (L 41699 6 1410) (L 41701 25 505) (L 41736 87 28) (L 41737 161 228);
  Path (L 41697 6 1282) (L 41698 25 377) (L 41734 85 92) (L 41735 160 177);
  Path (L 41695 6 1154) (L 41696 25 249) (L 41732 84 60) (L 41733 157 67);
  Path (L 41693 6 1026) (L 41694 25 121) (L 41730 83 28) (L 41731 155 98);
  Path (L 41691 6 898) (L 41692 24 1122) (L 41728 81 92) (L 41729 133 132);
  Path (L 41689 6 770) (L 41690 24 994) (L 41726 80 60) (L 41727 130 863);
  Path (L 41687 6 642) (L 41688 24 866) (L 41724 79 28) (L 41725 129 440);
  Path (L 41685 6 514) (L 41686 24 738) (L 41722 77 92) (L 41723 123 987);
  Path (L 41683 6 386) (L 41684 24 610) (L 41720 76 60) (L 41721 121 291);
  Path (L 41681 6 258) (L 41682 24 482) (L 41718 75 28) (L 41719 118 294);
  Path (L 41678 6 130) (L 41680 24 354) (L 41716 73 92) (L 41717 114 476);
  Path (L 41676 6 2) (L 41677 24 226) (L 41714 72 60) (L 41715 107 800);
  Path (L 41674 5 1103) (L 41675 24 98) (L 41712 71 28) (L 41713 103 1053);
  Path (L 41672 5 975) (L 41673 23 999) (L 41711 69 126) (L 41711 69 126)].
Definition lines89 := [
  Path (L 41783 7 504) (L 41784 25 1018) (L 41820 93 19) (L 41821 190 648);
  Path (L 41781 7 376) (L 41782 25 890) (L 41818 91 29) (L 41819 189 100);
  Path (L 41779 7 248) (L 41780 25 762) (L 41816 89 93) (L 41817 163 303);
  Path (L 41777 7 120) (L 41778 25 634) (L 41814 88 61) (L 41815 162 175);
  Path (L 41775 6 1411) (L 41776 25 506) (L 41812 87 29) (L 41813 161 229);
  Path (L 41773 6 1283) (L 41774 25 378) (L 41810 85 93) (L 41811 160 178);
  Path (L 41771 6 1155) (L 41772 25 250) (L 41808 84 61) (L 41809 157 68);
  Path (L 41769 6 1027) (L 41770 25 122) (L 41806 83 29) (L 41807 155 99);
  Path (L 41767 6 899) (L 41768 24 1123) (L 41804 81 93) (L 41805 133 133);
  Path (L 41765 6 771) (L 41766 24 995) (L 41802 80 61) (L 41803 130 864);
  Path (L 41762 6 643) (L 41763 24 867) (L 41800 79 29) (L 41801 129 441);
  Path (L 41760 6 515) (L 41761 24 739) (L 41798 77 93) (L 41799 123 988);
  Path (L 41758 6 387) (L 41759 24 611) (L 41796 76 61) (L 41797 121 292);
  Path (L 41756 6 259) (L 41757 24 483) (L 41794 75 29) (L 41795 118 295);
  Path (L 41754 6 131) (L 41755 24 355) (L 41790 73 93) (L 41791 114 477);
  Path (L 41752 6 3) (L 41753 24 227) (L 41788 72 61) (L 41789 107 801);
  Path (L 41750 5 1104) (L 41751 24 99) (L 41786 71 29) (L 41787 103 1054);
  Path (L 41748 5 976) (L 41749 23 1000) (L 41785 69 127) (L 41785 69 127)].
Definition lines90 := [
  Path (L 41859 7 505) (L 41860 25 1019) (L 41895 93 21) (L 41896 190 649);
  Path (L 41857 7 377) (L 41858 25 891) (L 41893 91 30) (L 41894 189 101);
  Path (L 41855 7 249) (L 41856 25 763) (L 41891 89 94) (L 41892 163 304);
  Path (L 41853 7 121) (L 41854 25 635) (L 41889 88 62) (L 41890 162 176);
  Path (L 41851 6 1412) (L 41852 25 507) (L 41887 87 30) (L 41888 161 230);
  Path (L 41848 6 1284) (L 41850 25 379) (L 41885 85 94) (L 41886 160 179);
  Path (L 41846 6 1156) (L 41847 25 251) (L 41883 84 62) (L 41884 157 69);
  Path (L 41844 6 1028) (L 41845 25 123) (L 41881 83 30) (L 41882 155 100);
  Path (L 41842 6 900) (L 41843 24 1124) (L 41879 81 94) (L 41880 133 134);
  Path (L 41840 6 772) (L 41841 24 996) (L 41876 80 62) (L 41878 130 865);
  Path (L 41838 6 644) (L 41839 24 868) (L 41874 79 30) (L 41875 129 442);
  Path (L 41836 6 516) (L 41837 24 740) (L 41872 77 94) (L 41873 123 989);
  Path (L 41834 6 388) (L 41835 24 612) (L 41870 76 62) (L 41871 121 293);
  Path (L 41832 6 260) (L 41833 24 484) (L 41868 75 30) (L 41869 118 296);
  Path (L 41830 6 132) (L 41831 24 356) (L 41866 73 94) (L 41867 114 478);
  Path (L 41828 6 4) (L 41829 24 228) (L 41864 72 62) (L 41865 107 802);
  Path (L 41826 5 1105) (L 41827 24 100) (L 41862 71 30) (L 41863 103 1055);
  Path (L 41824 5 977) (L 41825 23 1001) (L 41861 69 128) (L 41861 69 128)].
Definition lines91 := [
  Path (L 41934 7 506) (L 41935 25 1020) (L 41970 93 23) (L 41971 190 650);
  Path (L 41931 7 378) (L 41932 25 892) (L 41968 91 31) (L 41969 189 102);
  Path (L 41929 7 250) (L 41930 25 764) (L 41966 89 95) (L 41967 163 305);
  Path (L 41927 7 122) (L 41928 25 636) (L 41964 88 63) (L 41965 162 177);
  Path (L 41925 6 1413) (L 41926 25 508) (L 41962 87 31) (L 41963 161 231);
  Path (L 41923 6 1285) (L 41924 25 380) (L 41959 85 95) (L 41960 160 180);
  Path (L 41921 6 1157) (L 41922 25 252) (L 41957 84 63) (L 41958 157 70);
  Path (L 41919 6 1029) (L 41920 25 124) (L 41955 83 31) (L 41956 155 101);
  Path (L 41917 6 901) (L 41918 24 1125) (L 41953 81 95) (L 41954 133 135);
  Path (L 41915 6 773) (L 41916 24 997) (L 41951 80 63) (L 41952 130 866);
  Path (L 41913 6 645) (L 41914 24 869) (L 41949 79 31) (L 41950 129 443);
  Path (L 41911 6 517) (L 41912 24 741) (L 41947 77 95) (L 41948 123 990);
  Path (L 41909 6 389) (L 41910 24 613) (L 41945 76 63) (L 41946 121 294);
  Path (L 41907 6 261) (L 41908 24 485) (L 41943 75 31) (L 41944 118 297);
  Path (L 41905 6 133) (L 41906 24 357) (L 41941 73 95) (L 41942 114 479);
  Path (L 41903 6 5) (L 41904 24 229) (L 41939 72 63) (L 41940 107 803);
  Path (L 41900 5 1106) (L 41901 24 101) (L 41937 71 31) (L 41938 103 1056);
  Path (L 41898 5 978) (L 41899 23 1002) (L 41936 69 129) (L 41936 69 129)].
Local Lemma checked :
  ArbCheck.verified 88%nat lines88 /\
  ArbCheck.verified 89%nat lines89 /\
  ArbCheck.verified 90%nat lines90 /\
  ArbCheck.verified 91%nat lines91.
Proof.
  apply (ArbCheck.certify [
    false;false;false;false;false;true;true;true;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;true;true;true;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;true;false;true;true;true;false;true;true;true;false;true;
    true;true;false;true;true;true;false;true;true;true;false;true;false;true;false;false;
    false;false;false;false;false;false;false;true;false;false;false;true;false;false;false;false;
    false;false;true;false;false;false;true;false;false;true;false;true;false;false;false;false;
    false;true;true;false;false;true;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;true;false;true;false;false;
    true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;true;true]).
  vm_compute. reflexivity.
Qed.
Lemma cert88 : exists r, nth_error PrfUpdate.rows 88 = Some r /\ wiring 88 r lines88.
Proof. exact (proj1 checked). Qed.
Lemma cert89 : exists r, nth_error PrfUpdate.rows 89 = Some r /\ wiring 89 r lines89.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert90 : exists r, nth_error PrfUpdate.rows 90 = Some r /\ wiring 90 r lines90.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert91 : exists r, nth_error PrfUpdate.rows 91 = Some r /\ wiring 91 r lines91.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows22.
