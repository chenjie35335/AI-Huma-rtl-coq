From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows03.
Definition lines12 := [
  Path (L 35969 7 427) (L 35970 25 941) (L 36006 91 92) (L 36007 190 571);
  Path (L 35967 7 299) (L 35968 25 813) (L 36004 90 48) (L 36005 189 23);
  Path (L 35965 7 171) (L 35966 25 685) (L 36002 89 16) (L 36003 163 226);
  Path (L 35963 7 43) (L 35964 25 557) (L 36000 87 80) (L 36001 162 98);
  Path (L 35961 6 1334) (L 35962 25 429) (L 35998 86 48) (L 35999 161 152);
  Path (L 35959 6 1206) (L 35960 25 301) (L 35995 85 16) (L 35997 160 101);
  Path (L 35956 6 1078) (L 35958 25 173) (L 35993 83 80) (L 35994 156 1028);
  Path (L 35954 6 950) (L 35955 25 45) (L 35991 82 48) (L 35992 155 22);
  Path (L 35952 6 822) (L 35953 24 1046) (L 35989 81 16) (L 35990 133 56);
  Path (L 35950 6 694) (L 35951 24 918) (L 35987 79 80) (L 35988 130 787);
  Path (L 35948 6 566) (L 35949 24 790) (L 35985 78 48) (L 35986 129 364);
  Path (L 35946 6 438) (L 35947 24 662) (L 35983 77 16) (L 35984 123 911);
  Path (L 35944 6 310) (L 35945 24 534) (L 35981 75 80) (L 35982 121 215);
  Path (L 35942 6 182) (L 35943 24 406) (L 35979 74 48) (L 35980 118 218);
  Path (L 35940 6 54) (L 35941 24 278) (L 35977 73 16) (L 35978 114 400);
  Path (L 35938 5 1155) (L 35939 24 150) (L 35974 71 80) (L 35976 107 724);
  Path (L 35935 5 1027) (L 35937 24 22) (L 35972 70 48) (L 35973 103 977);
  Path (L 35933 5 899) (L 35934 23 923) (L 35971 69 50) (L 35971 69 50)].
Definition lines13 := [
  Path (L 36046 7 428) (L 36047 25 942) (L 36083 91 94) (L 36084 190 572);
  Path (L 36044 7 300) (L 36045 25 814) (L 36081 90 49) (L 36082 189 24);
  Path (L 36042 7 172) (L 36043 25 686) (L 36079 89 17) (L 36080 163 227);
  Path (L 36040 7 44) (L 36041 25 558) (L 36077 87 81) (L 36078 162 99);
  Path (L 36038 6 1335) (L 36039 25 430) (L 36075 86 49) (L 36076 161 153);
  Path (L 36036 6 1207) (L 36037 25 302) (L 36073 85 17) (L 36074 160 102);
  Path (L 36034 6 1079) (L 36035 25 174) (L 36070 83 81) (L 36071 156 1029);
  Path (L 36031 6 951) (L 36032 25 46) (L 36068 82 49) (L 36069 155 23);
  Path (L 36029 6 823) (L 36030 24 1047) (L 36066 81 17) (L 36067 133 57);
  Path (L 36027 6 695) (L 36028 24 919) (L 36064 79 81) (L 36065 130 788);
  Path (L 36025 6 567) (L 36026 24 791) (L 36062 78 49) (L 36063 129 365);
  Path (L 36023 6 439) (L 36024 24 663) (L 36060 77 17) (L 36061 123 912);
  Path (L 36021 6 311) (L 36022 24 535) (L 36058 75 81) (L 36059 121 216);
  Path (L 36019 6 183) (L 36020 24 407) (L 36056 74 49) (L 36057 118 219);
  Path (L 36017 6 55) (L 36018 24 279) (L 36054 73 17) (L 36055 114 401);
  Path (L 36015 5 1156) (L 36016 24 151) (L 36052 71 81) (L 36053 107 725);
  Path (L 36013 5 1028) (L 36014 24 23) (L 36049 70 49) (L 36050 103 978);
  Path (L 36009 5 900) (L 36010 23 924) (L 36048 69 51) (L 36048 69 51)].
Definition lines14 := [
  Path (L 36122 7 429) (L 36123 25 943) (L 36159 91 96) (L 36160 190 573);
  Path (L 36120 7 301) (L 36121 25 815) (L 36157 90 50) (L 36158 189 25);
  Path (L 36118 7 173) (L 36119 25 687) (L 36155 89 18) (L 36156 163 228);
  Path (L 36116 7 45) (L 36117 25 559) (L 36153 87 82) (L 36154 162 100);
  Path (L 36114 6 1336) (L 36115 25 431) (L 36151 86 50) (L 36152 161 154);
  Path (L 36112 6 1208) (L 36113 25 303) (L 36149 85 18) (L 36150 160 103);
  Path (L 36110 6 1080) (L 36111 25 175) (L 36146 83 82) (L 36148 156 1030);
  Path (L 36107 6 952) (L 36109 25 47) (L 36144 82 50) (L 36145 155 24);
  Path (L 36105 6 824) (L 36106 24 1048) (L 36142 81 18) (L 36143 133 58);
  Path (L 36103 6 696) (L 36104 24 920) (L 36140 79 82) (L 36141 130 789);
  Path (L 36101 6 568) (L 36102 24 792) (L 36138 78 50) (L 36139 129 366);
  Path (L 36099 6 440) (L 36100 24 664) (L 36136 77 18) (L 36137 123 913);
  Path (L 36097 6 312) (L 36098 24 536) (L 36134 75 82) (L 36135 121 217);
  Path (L 36095 6 184) (L 36096 24 408) (L 36132 74 50) (L 36133 118 220);
  Path (L 36093 6 56) (L 36094 24 280) (L 36130 73 18) (L 36131 114 402);
  Path (L 36091 5 1157) (L 36092 24 152) (L 36128 71 82) (L 36129 107 726);
  Path (L 36089 5 1029) (L 36090 24 24) (L 36125 70 50) (L 36127 103 979);
  Path (L 36086 5 901) (L 36088 23 925) (L 36124 69 52) (L 36124 69 52)].
Definition lines15 := [
  Path (L 36198 7 430) (L 36199 25 944) (L 36235 91 98) (L 36236 190 574);
  Path (L 36196 7 302) (L 36197 25 816) (L 36233 90 51) (L 36234 189 26);
  Path (L 36194 7 174) (L 36195 25 688) (L 36231 89 19) (L 36232 163 229);
  Path (L 36192 7 46) (L 36193 25 560) (L 36229 87 83) (L 36230 162 101);
  Path (L 36190 6 1337) (L 36191 25 432) (L 36227 86 51) (L 36228 161 155);
  Path (L 36188 6 1209) (L 36189 25 304) (L 36225 85 19) (L 36226 160 104);
  Path (L 36186 6 1081) (L 36187 25 176) (L 36223 83 83) (L 36224 156 1031);
  Path (L 36184 6 953) (L 36185 25 48) (L 36220 82 51) (L 36221 155 25);
  Path (L 36181 6 825) (L 36182 24 1049) (L 36218 81 19) (L 36219 133 59);
  Path (L 36179 6 697) (L 36180 24 921) (L 36216 79 83) (L 36217 130 790);
  Path (L 36177 6 569) (L 36178 24 793) (L 36214 78 51) (L 36215 129 367);
  Path (L 36175 6 441) (L 36176 24 665) (L 36212 77 19) (L 36213 123 914);
  Path (L 36173 6 313) (L 36174 24 537) (L 36210 75 83) (L 36211 121 218);
  Path (L 36171 6 185) (L 36172 24 409) (L 36208 74 51) (L 36209 118 221);
  Path (L 36169 6 57) (L 36170 24 281) (L 36206 73 19) (L 36207 114 403);
  Path (L 36167 5 1158) (L 36168 24 153) (L 36204 71 83) (L 36205 107 727);
  Path (L 36165 5 1030) (L 36166 24 25) (L 36202 70 51) (L 36203 103 980);
  Path (L 36163 5 902) (L 36164 23 926) (L 36200 69 53) (L 36200 69 53)].
Local Lemma checked :
  ArbCheck.verified 12%nat lines12 /\
  ArbCheck.verified 13%nat lines13 /\
  ArbCheck.verified 14%nat lines14 /\
  ArbCheck.verified 15%nat lines15.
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
Lemma cert12 : exists r, nth_error PrfUpdate.rows 12 = Some r /\ wiring 12 r lines12.
Proof. exact (proj1 checked). Qed.
Lemma cert13 : exists r, nth_error PrfUpdate.rows 13 = Some r /\ wiring 13 r lines13.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert14 : exists r, nth_error PrfUpdate.rows 14 = Some r /\ wiring 14 r lines14.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert15 : exists r, nth_error PrfUpdate.rows 15 = Some r /\ wiring 15 r lines15.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows03.
