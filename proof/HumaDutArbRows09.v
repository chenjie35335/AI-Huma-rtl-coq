From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows09.
Definition lines36 := [
  Path (L 37782 7 451) (L 37783 25 965) (L 37819 92 36) (L 37820 190 595);
  Path (L 37780 7 323) (L 37781 25 837) (L 37817 90 72) (L 37818 189 47);
  Path (L 37778 7 195) (L 37779 25 709) (L 37815 89 40) (L 37816 163 250);
  Path (L 37775 7 67) (L 37777 25 581) (L 37813 88 8) (L 37814 162 122);
  Path (L 37773 6 1358) (L 37774 25 453) (L 37811 86 72) (L 37812 161 176);
  Path (L 37771 6 1230) (L 37772 25 325) (L 37809 85 40) (L 37810 160 125);
  Path (L 37769 6 1102) (L 37770 25 197) (L 37807 84 8) (L 37808 157 15);
  Path (L 37767 6 974) (L 37768 25 69) (L 37804 82 72) (L 37806 155 46);
  Path (L 37765 6 846) (L 37766 24 1070) (L 37802 81 40) (L 37803 133 80);
  Path (L 37763 6 718) (L 37764 24 942) (L 37800 80 8) (L 37801 130 811);
  Path (L 37761 6 590) (L 37762 24 814) (L 37798 78 72) (L 37799 129 388);
  Path (L 37759 6 462) (L 37760 24 686) (L 37796 77 40) (L 37797 123 935);
  Path (L 37757 6 334) (L 37758 24 558) (L 37794 76 8) (L 37795 121 239);
  Path (L 37755 6 206) (L 37756 24 430) (L 37792 74 72) (L 37793 118 242);
  Path (L 37753 6 78) (L 37754 24 302) (L 37790 73 40) (L 37791 114 424);
  Path (L 37751 5 1179) (L 37752 24 174) (L 37788 72 8) (L 37789 107 748);
  Path (L 37749 5 1051) (L 37750 24 46) (L 37786 70 72) (L 37787 103 1001);
  Path (L 37747 5 923) (L 37748 23 947) (L 37784 69 74) (L 37784 69 74)].
Definition lines37 := [
  Path (L 37857 7 452) (L 37858 25 966) (L 37895 92 38) (L 37896 190 596);
  Path (L 37855 7 324) (L 37856 25 838) (L 37893 90 73) (L 37894 189 48);
  Path (L 37853 7 196) (L 37854 25 710) (L 37891 89 41) (L 37892 163 251);
  Path (L 37851 7 68) (L 37852 25 582) (L 37888 88 9) (L 37889 162 123);
  Path (L 37849 6 1359) (L 37850 25 454) (L 37886 86 73) (L 37887 161 177);
  Path (L 37847 6 1231) (L 37848 25 326) (L 37884 85 41) (L 37885 160 126);
  Path (L 37845 6 1103) (L 37846 25 198) (L 37882 84 9) (L 37883 157 16);
  Path (L 37843 6 975) (L 37844 25 70) (L 37880 82 73) (L 37881 155 47);
  Path (L 37841 6 847) (L 37842 24 1071) (L 37877 81 41) (L 37878 133 81);
  Path (L 37839 6 719) (L 37840 24 943) (L 37875 80 9) (L 37876 130 812);
  Path (L 37837 6 591) (L 37838 24 815) (L 37873 78 73) (L 37874 129 389);
  Path (L 37835 6 463) (L 37836 24 687) (L 37871 77 41) (L 37872 123 936);
  Path (L 37833 6 335) (L 37834 24 559) (L 37869 76 9) (L 37870 121 240);
  Path (L 37831 6 207) (L 37832 24 431) (L 37867 74 73) (L 37868 118 243);
  Path (L 37828 6 79) (L 37829 24 303) (L 37865 73 41) (L 37866 114 425);
  Path (L 37826 5 1180) (L 37827 24 175) (L 37863 72 9) (L 37864 107 749);
  Path (L 37824 5 1052) (L 37825 24 47) (L 37861 70 73) (L 37862 103 1002);
  Path (L 37822 5 924) (L 37823 23 948) (L 37860 69 75) (L 37860 69 75)].
Definition lines38 := [
  Path (L 37933 7 453) (L 37934 25 967) (L 37969 92 40) (L 37970 190 597);
  Path (L 37931 7 325) (L 37932 25 839) (L 37967 90 74) (L 37968 189 49);
  Path (L 37929 7 197) (L 37930 25 711) (L 37965 89 42) (L 37966 163 252);
  Path (L 37927 7 69) (L 37928 25 583) (L 37963 88 10) (L 37964 162 124);
  Path (L 37925 6 1360) (L 37926 25 455) (L 37961 86 74) (L 37962 161 178);
  Path (L 37923 6 1232) (L 37924 25 327) (L 37959 85 42) (L 37960 160 127);
  Path (L 37921 6 1104) (L 37922 25 199) (L 37957 84 10) (L 37958 157 17);
  Path (L 37919 6 976) (L 37920 25 71) (L 37955 82 74) (L 37956 155 48);
  Path (L 37917 6 848) (L 37918 24 1072) (L 37953 81 42) (L 37954 133 82);
  Path (L 37914 6 720) (L 37916 24 944) (L 37951 80 10) (L 37952 130 813);
  Path (L 37912 6 592) (L 37913 24 816) (L 37949 78 74) (L 37950 129 390);
  Path (L 37910 6 464) (L 37911 24 688) (L 37947 77 42) (L 37948 123 937);
  Path (L 37908 6 336) (L 37909 24 560) (L 37945 76 10) (L 37946 121 241);
  Path (L 37906 6 208) (L 37907 24 432) (L 37942 74 74) (L 37944 118 244);
  Path (L 37904 6 80) (L 37905 24 304) (L 37940 73 42) (L 37941 114 426);
  Path (L 37902 5 1181) (L 37903 24 176) (L 37938 72 10) (L 37939 107 750);
  Path (L 37900 5 1053) (L 37901 24 48) (L 37936 70 74) (L 37937 103 1003);
  Path (L 37898 5 925) (L 37899 23 949) (L 37935 69 76) (L 37935 69 76)].
Definition lines39 := [
  Path (L 38008 7 454) (L 38009 25 968) (L 38044 92 42) (L 38045 190 598);
  Path (L 38006 7 326) (L 38007 25 840) (L 38042 90 75) (L 38043 189 50);
  Path (L 38004 7 198) (L 38005 25 712) (L 38040 89 43) (L 38041 163 253);
  Path (L 38002 7 70) (L 38003 25 584) (L 38038 88 11) (L 38039 162 125);
  Path (L 38000 6 1361) (L 38001 25 456) (L 38036 86 75) (L 38037 161 179);
  Path (L 37997 6 1233) (L 37998 25 328) (L 38034 85 43) (L 38035 160 128);
  Path (L 37995 6 1105) (L 37996 25 200) (L 38032 84 11) (L 38033 157 18);
  Path (L 37993 6 977) (L 37994 25 72) (L 38030 82 75) (L 38031 155 49);
  Path (L 37991 6 849) (L 37992 24 1073) (L 38028 81 43) (L 38029 133 83);
  Path (L 37989 6 721) (L 37990 24 945) (L 38025 80 11) (L 38026 130 814);
  Path (L 37987 6 593) (L 37988 24 817) (L 38023 78 75) (L 38024 129 391);
  Path (L 37985 6 465) (L 37986 24 689) (L 38021 77 43) (L 38022 123 938);
  Path (L 37983 6 337) (L 37984 24 561) (L 38019 76 11) (L 38020 121 242);
  Path (L 37981 6 209) (L 37982 24 433) (L 38017 74 75) (L 38018 118 245);
  Path (L 37979 6 81) (L 37980 24 305) (L 38015 73 43) (L 38016 114 427);
  Path (L 37977 5 1182) (L 37978 24 177) (L 38013 72 11) (L 38014 107 751);
  Path (L 37975 5 1054) (L 37976 24 49) (L 38011 70 75) (L 38012 103 1004);
  Path (L 37973 5 926) (L 37974 23 950) (L 38010 69 77) (L 38010 69 77)].
Local Lemma checked :
  ArbCheck.verified 36%nat lines36 /\
  ArbCheck.verified 37%nat lines37 /\
  ArbCheck.verified 38%nat lines38 /\
  ArbCheck.verified 39%nat lines39.
Proof.
  apply (ArbCheck.certify [
    false;false;false;false;false;true;true;true;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;true;true;true;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;true;true;false;true;true;true;false;true;true;true;false;
    true;true;true;false;true;true;true;false;true;true;true;false;true;false;false;false;
    false;false;false;false;false;false;false;true;false;false;false;true;false;false;false;false;
    false;false;true;false;false;false;true;false;false;true;false;true;false;false;false;false;
    false;true;true;false;false;true;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;true;false;true;false;false;
    true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;true;true]).
  vm_compute. reflexivity.
Qed.
Lemma cert36 : exists r, nth_error PrfUpdate.rows 36 = Some r /\ wiring 36 r lines36.
Proof. exact (proj1 checked). Qed.
Lemma cert37 : exists r, nth_error PrfUpdate.rows 37 = Some r /\ wiring 37 r lines37.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert38 : exists r, nth_error PrfUpdate.rows 38 = Some r /\ wiring 38 r lines38.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert39 : exists r, nth_error PrfUpdate.rows 39 = Some r /\ wiring 39 r lines39.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows09.
