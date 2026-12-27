From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows26.
Definition lines104 := [
  Path (L 42911 7 519) (L 42912 25 1033) (L 42947 93 49) (L 42948 190 663);
  Path (L 42909 7 391) (L 42910 25 905) (L 42945 91 44) (L 42946 189 115);
  Path (L 42905 7 263) (L 42908 25 777) (L 42943 90 12) (L 42944 163 318);
  Path (L 42903 7 135) (L 42904 25 649) (L 42941 88 76) (L 42942 162 190);
  Path (L 42901 7 7) (L 42902 25 521) (L 42939 87 44) (L 42940 161 244);
  Path (L 42899 6 1298) (L 42900 25 393) (L 42937 86 12) (L 42938 160 193);
  Path (L 42897 6 1170) (L 42898 25 265) (L 42934 84 76) (L 42936 157 83);
  Path (L 42895 6 1042) (L 42896 25 137) (L 42932 83 44) (L 42933 155 114);
  Path (L 42893 6 914) (L 42894 25 9) (L 42930 82 12) (L 42931 133 148);
  Path (L 42891 6 786) (L 42892 24 1010) (L 42928 80 76) (L 42929 130 879);
  Path (L 42889 6 658) (L 42890 24 882) (L 42926 79 44) (L 42927 129 456);
  Path (L 42887 6 530) (L 42888 24 754) (L 42924 78 12) (L 42925 123 1003);
  Path (L 42885 6 402) (L 42886 24 626) (L 42922 76 76) (L 42923 121 307);
  Path (L 42883 6 274) (L 42884 24 498) (L 42920 75 44) (L 42921 118 310);
  Path (L 42881 6 146) (L 42882 24 370) (L 42918 74 12) (L 42919 114 492);
  Path (L 42879 6 18) (L 42880 24 242) (L 42916 72 76) (L 42917 107 816);
  Path (L 42877 5 1119) (L 42878 24 114) (L 42914 71 44) (L 42915 103 1069);
  Path (L 42874 5 991) (L 42876 23 1015) (L 42913 70 12) (L 42913 70 12)].
Definition lines105 := [
  Path (L 42985 7 520) (L 42986 25 1034) (L 43022 93 51) (L 43023 190 664);
  Path (L 42983 7 392) (L 42984 25 906) (L 43020 91 45) (L 43021 189 116);
  Path (L 42981 7 264) (L 42982 25 778) (L 43017 90 13) (L 43018 163 319);
  Path (L 42979 7 136) (L 42980 25 650) (L 43015 88 77) (L 43016 162 191);
  Path (L 42977 7 8) (L 42978 25 522) (L 43013 87 45) (L 43014 161 245);
  Path (L 42975 6 1299) (L 42976 25 394) (L 43011 86 13) (L 43012 160 194);
  Path (L 42973 6 1171) (L 42974 25 266) (L 43009 84 77) (L 43010 157 84);
  Path (L 42971 6 1043) (L 42972 25 138) (L 43007 83 45) (L 43008 155 115);
  Path (L 42969 6 915) (L 42970 25 10) (L 43005 82 13) (L 43006 133 149);
  Path (L 42967 6 787) (L 42968 24 1011) (L 43003 80 77) (L 43004 130 880);
  Path (L 42965 6 659) (L 42966 24 883) (L 43001 79 45) (L 43002 129 457);
  Path (L 42963 6 531) (L 42964 24 755) (L 42999 78 13) (L 43000 123 1004);
  Path (L 42961 6 403) (L 42962 24 627) (L 42997 76 77) (L 42998 121 308);
  Path (L 42958 6 275) (L 42959 24 499) (L 42995 75 45) (L 42996 118 311);
  Path (L 42956 6 147) (L 42957 24 371) (L 42993 74 13) (L 42994 114 493);
  Path (L 42954 6 19) (L 42955 24 243) (L 42991 72 77) (L 42992 107 817);
  Path (L 42952 5 1120) (L 42953 24 115) (L 42989 71 45) (L 42990 103 1070);
  Path (L 42950 5 992) (L 42951 23 1016) (L 42987 70 13) (L 42987 70 13)].
Definition lines106 := [
  Path (L 43060 7 521) (L 43061 25 1035) (L 43096 93 53) (L 43097 190 665);
  Path (L 43058 7 393) (L 43059 25 907) (L 43094 91 46) (L 43095 189 117);
  Path (L 43056 7 265) (L 43057 25 779) (L 43092 90 14) (L 43093 163 320);
  Path (L 43054 7 137) (L 43055 25 651) (L 43090 88 78) (L 43091 162 192);
  Path (L 43052 7 9) (L 43053 25 523) (L 43088 87 46) (L 43089 161 246);
  Path (L 43050 6 1300) (L 43051 25 395) (L 43086 86 14) (L 43087 160 195);
  Path (L 43048 6 1172) (L 43049 25 267) (L 43084 84 78) (L 43085 157 85);
  Path (L 43046 6 1044) (L 43047 25 139) (L 43082 83 46) (L 43083 155 116);
  Path (L 43043 6 916) (L 43045 25 11) (L 43080 82 14) (L 43081 133 150);
  Path (L 43041 6 788) (L 43042 24 1012) (L 43078 80 78) (L 43079 130 881);
  Path (L 43039 6 660) (L 43040 24 884) (L 43076 79 46) (L 43077 129 458);
  Path (L 43037 6 532) (L 43038 24 756) (L 43074 78 14) (L 43075 123 1005);
  Path (L 43035 6 404) (L 43036 24 628) (L 43071 76 78) (L 43073 121 309);
  Path (L 43033 6 276) (L 43034 24 500) (L 43069 75 46) (L 43070 118 312);
  Path (L 43031 6 148) (L 43032 24 372) (L 43067 74 14) (L 43068 114 494);
  Path (L 43029 6 20) (L 43030 24 244) (L 43065 72 78) (L 43066 107 818);
  Path (L 43027 5 1121) (L 43028 24 116) (L 43063 71 46) (L 43064 103 1071);
  Path (L 43025 5 993) (L 43026 23 1017) (L 43062 70 14) (L 43062 70 14)].
Definition lines107 := [
  Path (L 43135 7 522) (L 43136 25 1036) (L 43171 93 55) (L 43172 190 666);
  Path (L 43133 7 394) (L 43134 25 908) (L 43169 91 47) (L 43170 189 118);
  Path (L 43131 7 266) (L 43132 25 780) (L 43167 90 15) (L 43168 163 321);
  Path (L 43129 7 138) (L 43130 25 652) (L 43165 88 79) (L 43166 162 193);
  Path (L 43126 7 10) (L 43127 25 524) (L 43163 87 47) (L 43164 161 247);
  Path (L 43124 6 1301) (L 43125 25 396) (L 43161 86 15) (L 43162 160 196);
  Path (L 43122 6 1173) (L 43123 25 268) (L 43159 84 79) (L 43160 157 86);
  Path (L 43120 6 1045) (L 43121 25 140) (L 43157 83 47) (L 43158 155 117);
  Path (L 43118 6 917) (L 43119 25 12) (L 43154 82 15) (L 43155 133 151);
  Path (L 43116 6 789) (L 43117 24 1013) (L 43152 80 79) (L 43153 130 882);
  Path (L 43114 6 661) (L 43115 24 885) (L 43150 79 47) (L 43151 129 459);
  Path (L 43112 6 533) (L 43113 24 757) (L 43148 78 15) (L 43149 123 1006);
  Path (L 43110 6 405) (L 43111 24 629) (L 43146 76 79) (L 43147 121 310);
  Path (L 43108 6 277) (L 43109 24 501) (L 43144 75 47) (L 43145 118 313);
  Path (L 43106 6 149) (L 43107 24 373) (L 43142 74 15) (L 43143 114 495);
  Path (L 43104 6 21) (L 43105 24 245) (L 43140 72 79) (L 43141 107 819);
  Path (L 43102 5 1122) (L 43103 24 117) (L 43138 71 47) (L 43139 103 1072);
  Path (L 43100 5 994) (L 43101 23 1018) (L 43137 70 15) (L 43137 70 15)].
Local Lemma checked :
  ArbCheck.verified 104%nat lines104 /\
  ArbCheck.verified 105%nat lines105 /\
  ArbCheck.verified 106%nat lines106 /\
  ArbCheck.verified 107%nat lines107.
Proof.
  apply (ArbCheck.certify [
    false;false;false;false;false;true;true;true;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;true;true;true;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;true;true;true;false;true;true;true;false;true;true;
    true;false;true;true;true;false;true;true;true;false;true;true;false;true;false;false;
    false;false;false;false;false;false;false;true;false;false;false;true;false;false;false;false;
    false;false;true;false;false;false;true;false;false;true;false;true;false;false;false;false;
    false;true;true;false;false;true;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;true;false;true;false;false;
    true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;true;true]).
  vm_compute. reflexivity.
Qed.
Lemma cert104 : exists r, nth_error PrfUpdate.rows 104 = Some r /\ wiring 104 r lines104.
Proof. exact (proj1 checked). Qed.
Lemma cert105 : exists r, nth_error PrfUpdate.rows 105 = Some r /\ wiring 105 r lines105.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert106 : exists r, nth_error PrfUpdate.rows 106 = Some r /\ wiring 106 r lines106.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert107 : exists r, nth_error PrfUpdate.rows 107 = Some r /\ wiring 107 r lines107.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows26.
