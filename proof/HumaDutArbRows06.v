From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows06.
Definition lines24 := [
  Path (L 36881 7 439) (L 36882 25 953) (L 36918 92 12) (L 36919 190 583);
  Path (L 36879 7 311) (L 36880 25 825) (L 36915 90 60) (L 36917 189 35);
  Path (L 36877 7 183) (L 36878 25 697) (L 36913 89 28) (L 36914 163 238);
  Path (L 36875 7 55) (L 36876 25 569) (L 36911 87 92) (L 36912 162 110);
  Path (L 36873 6 1346) (L 36874 25 441) (L 36909 86 60) (L 36910 161 164);
  Path (L 36871 6 1218) (L 36872 25 313) (L 36907 85 28) (L 36908 160 113);
  Path (L 36869 6 1090) (L 36870 25 185) (L 36905 83 92) (L 36906 157 3);
  Path (L 36867 6 962) (L 36868 25 57) (L 36903 82 60) (L 36904 155 34);
  Path (L 36865 6 834) (L 36866 24 1058) (L 36901 81 28) (L 36902 133 68);
  Path (L 36863 6 706) (L 36864 24 930) (L 36899 79 92) (L 36900 130 799);
  Path (L 36861 6 578) (L 36862 24 802) (L 36897 78 60) (L 36898 129 376);
  Path (L 36859 6 450) (L 36860 24 674) (L 36895 77 28) (L 36896 123 923);
  Path (L 36856 6 322) (L 36858 24 546) (L 36893 75 92) (L 36894 121 227);
  Path (L 36854 6 194) (L 36855 24 418) (L 36891 74 60) (L 36892 118 230);
  Path (L 36852 6 66) (L 36853 24 290) (L 36889 73 28) (L 36890 114 412);
  Path (L 36850 5 1167) (L 36851 24 162) (L 36887 71 92) (L 36888 107 736);
  Path (L 36848 5 1039) (L 36849 24 34) (L 36884 70 60) (L 36886 103 989);
  Path (L 36846 5 911) (L 36847 23 935) (L 36883 69 62) (L 36883 69 62)].
Definition lines25 := [
  Path (L 36956 7 440) (L 36957 25 954) (L 36992 92 14) (L 36993 190 584);
  Path (L 36954 7 312) (L 36955 25 826) (L 36990 90 61) (L 36991 189 36);
  Path (L 36952 7 184) (L 36953 25 698) (L 36988 89 29) (L 36989 163 239);
  Path (L 36950 7 56) (L 36951 25 570) (L 36986 87 93) (L 36987 162 111);
  Path (L 36948 6 1347) (L 36949 25 442) (L 36984 86 61) (L 36985 161 165);
  Path (L 36946 6 1219) (L 36947 25 314) (L 36982 85 29) (L 36983 160 114);
  Path (L 36944 6 1091) (L 36945 25 186) (L 36980 83 93) (L 36981 157 4);
  Path (L 36942 6 963) (L 36943 25 58) (L 36978 82 61) (L 36979 155 35);
  Path (L 36939 6 835) (L 36940 24 1059) (L 36976 81 29) (L 36977 133 69);
  Path (L 36937 6 707) (L 36938 24 931) (L 36974 79 93) (L 36975 130 800);
  Path (L 36935 6 579) (L 36936 24 803) (L 36972 78 61) (L 36973 129 377);
  Path (L 36933 6 451) (L 36934 24 675) (L 36970 77 29) (L 36971 123 924);
  Path (L 36931 6 323) (L 36932 24 547) (L 36967 75 93) (L 36968 121 228);
  Path (L 36929 6 195) (L 36930 24 419) (L 36965 74 61) (L 36966 118 231);
  Path (L 36927 6 67) (L 36928 24 291) (L 36963 73 29) (L 36964 114 413);
  Path (L 36925 5 1168) (L 36926 24 163) (L 36961 71 93) (L 36962 107 737);
  Path (L 36923 5 1040) (L 36924 24 35) (L 36959 70 61) (L 36960 103 990);
  Path (L 36921 5 912) (L 36922 23 936) (L 36958 69 63) (L 36958 69 63)].
Definition lines26 := [
  Path (L 37031 7 441) (L 37032 25 955) (L 37068 92 16) (L 37069 190 585);
  Path (L 37029 7 313) (L 37030 25 827) (L 37066 90 62) (L 37067 189 37);
  Path (L 37027 7 185) (L 37028 25 699) (L 37064 89 30) (L 37065 163 240);
  Path (L 37024 7 57) (L 37026 25 571) (L 37062 87 94) (L 37063 162 112);
  Path (L 37022 6 1348) (L 37023 25 443) (L 37060 86 62) (L 37061 161 166);
  Path (L 37020 6 1220) (L 37021 25 315) (L 37058 85 30) (L 37059 160 115);
  Path (L 37018 6 1092) (L 37019 25 187) (L 37056 83 94) (L 37057 157 5);
  Path (L 37016 6 964) (L 37017 25 59) (L 37053 82 62) (L 37055 155 36);
  Path (L 37014 6 836) (L 37015 24 1060) (L 37051 81 30) (L 37052 133 70);
  Path (L 37012 6 708) (L 37013 24 932) (L 37049 79 94) (L 37050 130 801);
  Path (L 37010 6 580) (L 37011 24 804) (L 37047 78 62) (L 37048 129 378);
  Path (L 37008 6 452) (L 37009 24 676) (L 37045 77 30) (L 37046 123 925);
  Path (L 37006 6 324) (L 37007 24 548) (L 37042 75 94) (L 37044 121 229);
  Path (L 37004 6 196) (L 37005 24 420) (L 37040 74 62) (L 37041 118 232);
  Path (L 37002 6 68) (L 37003 24 292) (L 37038 73 30) (L 37039 114 414);
  Path (L 37000 5 1169) (L 37001 24 164) (L 37036 71 94) (L 37037 107 738);
  Path (L 36998 5 1041) (L 36999 24 36) (L 37034 70 62) (L 37035 103 991);
  Path (L 36996 5 913) (L 36997 23 937) (L 37033 69 64) (L 37033 69 64)].
Definition lines27 := [
  Path (L 37106 7 442) (L 37107 25 956) (L 37144 92 18) (L 37145 190 586);
  Path (L 37104 7 314) (L 37105 25 828) (L 37142 90 63) (L 37143 189 38);
  Path (L 37102 7 186) (L 37103 25 700) (L 37140 89 31) (L 37141 163 241);
  Path (L 37100 7 58) (L 37101 25 572) (L 37136 87 95) (L 37137 162 113);
  Path (L 37098 6 1349) (L 37099 25 444) (L 37134 86 63) (L 37135 161 167);
  Path (L 37096 6 1221) (L 37097 25 316) (L 37132 85 31) (L 37133 160 116);
  Path (L 37094 6 1093) (L 37095 25 188) (L 37130 83 95) (L 37131 157 6);
  Path (L 37092 6 965) (L 37093 25 60) (L 37128 82 63) (L 37129 155 37);
  Path (L 37090 6 837) (L 37091 24 1061) (L 37126 81 31) (L 37127 133 71);
  Path (L 37088 6 709) (L 37089 24 933) (L 37124 79 95) (L 37125 130 802);
  Path (L 37086 6 581) (L 37087 24 805) (L 37122 78 63) (L 37123 129 379);
  Path (L 37084 6 453) (L 37085 24 677) (L 37120 77 31) (L 37121 123 926);
  Path (L 37082 6 325) (L 37083 24 549) (L 37118 75 95) (L 37119 121 230);
  Path (L 37080 6 197) (L 37081 24 421) (L 37116 74 63) (L 37117 118 233);
  Path (L 37077 6 69) (L 37078 24 293) (L 37114 73 31) (L 37115 114 415);
  Path (L 37075 5 1170) (L 37076 24 165) (L 37112 71 95) (L 37113 107 739);
  Path (L 37073 5 1042) (L 37074 24 37) (L 37110 70 63) (L 37111 103 992);
  Path (L 37071 5 914) (L 37072 23 938) (L 37109 69 65) (L 37109 69 65)].
Local Lemma checked :
  ArbCheck.verified 24%nat lines24 /\
  ArbCheck.verified 25%nat lines25 /\
  ArbCheck.verified 26%nat lines26 /\
  ArbCheck.verified 27%nat lines27.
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
    false;false;false;false;false;false;false;false;false;false;false;true;false;true;false;false;
    true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;true;true]).
  vm_compute. reflexivity.
Qed.
Lemma cert24 : exists r, nth_error PrfUpdate.rows 24 = Some r /\ wiring 24 r lines24.
Proof. exact (proj1 checked). Qed.
Lemma cert25 : exists r, nth_error PrfUpdate.rows 25 = Some r /\ wiring 25 r lines25.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert26 : exists r, nth_error PrfUpdate.rows 26 = Some r /\ wiring 26 r lines26.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert27 : exists r, nth_error PrfUpdate.rows 27 = Some r /\ wiring 27 r lines27.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows06.
