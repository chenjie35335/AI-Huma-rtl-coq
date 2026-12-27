From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows19.
Definition lines76 := [
  Path (L 40796 7 491) (L 40797 25 1005) (L 40833 92 116) (L 40834 190 635);
  Path (L 40794 7 363) (L 40795 25 877) (L 40831 91 16) (L 40832 189 87);
  Path (L 40792 7 235) (L 40793 25 749) (L 40828 89 80) (L 40830 163 290);
  Path (L 40790 7 107) (L 40791 25 621) (L 40826 88 48) (L 40827 162 162);
  Path (L 40788 6 1398) (L 40789 25 493) (L 40824 87 16) (L 40825 161 216);
  Path (L 40786 6 1270) (L 40787 25 365) (L 40822 85 80) (L 40823 160 165);
  Path (L 40784 6 1142) (L 40785 25 237) (L 40820 84 48) (L 40821 157 55);
  Path (L 40782 6 1014) (L 40783 25 109) (L 40818 83 16) (L 40819 155 86);
  Path (L 40780 6 886) (L 40781 24 1110) (L 40816 81 80) (L 40817 133 120);
  Path (L 40778 6 758) (L 40779 24 982) (L 40814 80 48) (L 40815 130 851);
  Path (L 40776 6 630) (L 40777 24 854) (L 40812 79 16) (L 40813 129 428);
  Path (L 40774 6 502) (L 40775 24 726) (L 40810 77 80) (L 40811 123 975);
  Path (L 40772 6 374) (L 40773 24 598) (L 40808 76 48) (L 40809 121 279);
  Path (L 40769 6 246) (L 40771 24 470) (L 40806 75 16) (L 40807 118 282);
  Path (L 40767 6 118) (L 40768 24 342) (L 40804 73 80) (L 40805 114 464);
  Path (L 40765 5 1219) (L 40766 24 214) (L 40802 72 48) (L 40803 107 788);
  Path (L 40763 5 1091) (L 40764 24 86) (L 40800 71 16) (L 40801 103 1041);
  Path (L 40761 5 963) (L 40762 23 987) (L 40798 69 114) (L 40798 69 114)].
Definition lines77 := [
  Path (L 40872 7 492) (L 40873 25 1006) (L 40908 92 118) (L 40909 190 636);
  Path (L 40870 7 364) (L 40871 25 878) (L 40906 91 17) (L 40907 189 88);
  Path (L 40868 7 236) (L 40869 25 750) (L 40904 89 81) (L 40905 163 291);
  Path (L 40866 7 108) (L 40867 25 622) (L 40902 88 49) (L 40903 162 163);
  Path (L 40864 6 1399) (L 40865 25 494) (L 40900 87 17) (L 40901 161 217);
  Path (L 40862 6 1271) (L 40863 25 366) (L 40898 85 81) (L 40899 160 166);
  Path (L 40860 6 1143) (L 40861 25 238) (L 40896 84 49) (L 40897 157 56);
  Path (L 40858 6 1015) (L 40859 25 110) (L 40894 83 17) (L 40895 155 87);
  Path (L 40856 6 887) (L 40857 24 1111) (L 40892 81 81) (L 40893 133 121);
  Path (L 40852 6 759) (L 40853 24 983) (L 40890 80 49) (L 40891 130 852);
  Path (L 40850 6 631) (L 40851 24 855) (L 40888 79 17) (L 40889 129 429);
  Path (L 40848 6 503) (L 40849 24 727) (L 40886 77 81) (L 40887 123 976);
  Path (L 40846 6 375) (L 40847 24 599) (L 40884 76 49) (L 40885 121 280);
  Path (L 40844 6 247) (L 40845 24 471) (L 40881 75 17) (L 40882 118 283);
  Path (L 40842 6 119) (L 40843 24 343) (L 40879 73 81) (L 40880 114 465);
  Path (L 40840 5 1220) (L 40841 24 215) (L 40877 72 49) (L 40878 107 789);
  Path (L 40838 5 1092) (L 40839 24 87) (L 40875 71 17) (L 40876 103 1042);
  Path (L 40836 5 964) (L 40837 23 988) (L 40874 69 115) (L 40874 69 115)].
Definition lines78 := [
  Path (L 40947 7 493) (L 40948 25 1007) (L 40985 92 120) (L 40986 190 637);
  Path (L 40945 7 365) (L 40946 25 879) (L 40983 91 18) (L 40984 189 89);
  Path (L 40943 7 237) (L 40944 25 751) (L 40981 89 82) (L 40982 163 292);
  Path (L 40941 7 109) (L 40942 25 623) (L 40979 88 50) (L 40980 162 164);
  Path (L 40939 6 1400) (L 40940 25 495) (L 40977 87 18) (L 40978 161 218);
  Path (L 40937 6 1272) (L 40938 25 367) (L 40975 85 82) (L 40976 160 167);
  Path (L 40935 6 1144) (L 40936 25 239) (L 40973 84 50) (L 40974 157 57);
  Path (L 40933 6 1016) (L 40934 25 111) (L 40971 83 18) (L 40972 155 88);
  Path (L 40931 6 888) (L 40932 24 1112) (L 40968 81 82) (L 40970 133 122);
  Path (L 40928 6 760) (L 40930 24 984) (L 40966 80 50) (L 40967 130 853);
  Path (L 40926 6 632) (L 40927 24 856) (L 40964 79 18) (L 40965 129 430);
  Path (L 40924 6 504) (L 40925 24 728) (L 40962 77 82) (L 40963 123 977);
  Path (L 40922 6 376) (L 40923 24 600) (L 40960 76 50) (L 40961 121 281);
  Path (L 40920 6 248) (L 40921 24 472) (L 40958 75 18) (L 40959 118 284);
  Path (L 40918 6 120) (L 40919 24 344) (L 40956 73 82) (L 40957 114 466);
  Path (L 40916 5 1221) (L 40917 24 216) (L 40954 72 50) (L 40955 107 790);
  Path (L 40914 5 1093) (L 40915 24 88) (L 40952 71 18) (L 40953 103 1043);
  Path (L 40912 5 965) (L 40913 23 989) (L 40951 69 116) (L 40951 69 116)].
Definition lines79 := [
  Path (L 41024 7 494) (L 41025 25 1008) (L 41061 92 122) (L 41062 190 638);
  Path (L 41022 7 366) (L 41023 25 880) (L 41059 91 19) (L 41060 189 90);
  Path (L 41020 7 238) (L 41021 25 752) (L 41057 89 83) (L 41058 163 293);
  Path (L 41018 7 110) (L 41019 25 624) (L 41055 88 51) (L 41056 162 165);
  Path (L 41016 6 1401) (L 41017 25 496) (L 41053 87 19) (L 41054 161 219);
  Path (L 41014 6 1273) (L 41015 25 368) (L 41051 85 83) (L 41052 160 168);
  Path (L 41012 6 1145) (L 41013 25 240) (L 41049 84 51) (L 41050 157 58);
  Path (L 41010 6 1017) (L 41011 25 112) (L 41047 83 19) (L 41048 155 89);
  Path (L 41008 6 889) (L 41009 24 1113) (L 41045 81 83) (L 41046 133 123);
  Path (L 41006 6 761) (L 41007 24 985) (L 41042 80 51) (L 41043 130 854);
  Path (L 41003 6 633) (L 41004 24 857) (L 41040 79 19) (L 41041 129 431);
  Path (L 41001 6 505) (L 41002 24 729) (L 41038 77 83) (L 41039 123 978);
  Path (L 40999 6 377) (L 41000 24 601) (L 41036 76 51) (L 41037 121 282);
  Path (L 40997 6 249) (L 40998 24 473) (L 41034 75 19) (L 41035 118 285);
  Path (L 40995 6 121) (L 40996 24 345) (L 41032 73 83) (L 41033 114 467);
  Path (L 40993 5 1222) (L 40994 24 217) (L 41030 72 51) (L 41031 107 791);
  Path (L 40991 5 1094) (L 40992 24 89) (L 41028 71 19) (L 41029 103 1044);
  Path (L 40989 5 966) (L 40990 23 990) (L 41027 69 117) (L 41027 69 117)].
Local Lemma checked :
  ArbCheck.verified 76%nat lines76 /\
  ArbCheck.verified 77%nat lines77 /\
  ArbCheck.verified 78%nat lines78 /\
  ArbCheck.verified 79%nat lines79.
Proof.
  apply (ArbCheck.certify [
    false;false;false;false;false;true;true;true;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;true;true;true;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;true;false;true;true;true;false;true;true;true;false;true;
    true;true;false;true;true;true;false;true;true;true;false;true;true;false;false;false;
    false;false;false;false;false;false;false;true;false;false;false;true;false;false;false;false;
    false;false;true;false;false;false;true;false;false;true;false;true;false;false;false;false;
    false;true;true;false;false;true;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;true;false;true;false;false;
    true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;true;true]).
  vm_compute. reflexivity.
Qed.
Lemma cert76 : exists r, nth_error PrfUpdate.rows 76 = Some r /\ wiring 76 r lines76.
Proof. exact (proj1 checked). Qed.
Lemma cert77 : exists r, nth_error PrfUpdate.rows 77 = Some r /\ wiring 77 r lines77.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert78 : exists r, nth_error PrfUpdate.rows 78 = Some r /\ wiring 78 r lines78.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert79 : exists r, nth_error PrfUpdate.rows 79 = Some r /\ wiring 79 r lines79.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows19.
