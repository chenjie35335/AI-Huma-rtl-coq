From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows23.
Definition lines92 := [
  Path (L 42008 7 507) (L 42009 25 1021) (L 42044 93 25) (L 42046 190 651);
  Path (L 42006 7 379) (L 42007 25 893) (L 42042 91 32) (L 42043 189 103);
  Path (L 42004 7 251) (L 42005 25 765) (L 42040 90 0) (L 42041 163 306);
  Path (L 42002 7 123) (L 42003 25 637) (L 42038 88 64) (L 42039 162 178);
  Path (L 42000 6 1414) (L 42001 25 509) (L 42036 87 32) (L 42037 161 232);
  Path (L 41998 6 1286) (L 41999 25 381) (L 42034 86 0) (L 42035 160 181);
  Path (L 41996 6 1158) (L 41997 25 253) (L 42032 84 64) (L 42033 157 71);
  Path (L 41994 6 1030) (L 41995 25 125) (L 42030 83 32) (L 42031 155 102);
  Path (L 41992 6 902) (L 41993 24 1126) (L 42028 82 0) (L 42029 133 136);
  Path (L 41990 6 774) (L 41991 24 998) (L 42026 80 64) (L 42027 130 867);
  Path (L 41988 6 646) (L 41989 24 870) (L 42024 79 32) (L 42025 129 444);
  Path (L 41985 6 518) (L 41987 24 742) (L 42022 78 0) (L 42023 123 991);
  Path (L 41983 6 390) (L 41984 24 614) (L 42020 76 64) (L 42021 121 295);
  Path (L 41981 6 262) (L 41982 24 486) (L 42018 75 32) (L 42019 118 298);
  Path (L 41979 6 134) (L 41980 24 358) (L 42016 74 0) (L 42017 114 480);
  Path (L 41977 6 6) (L 41978 24 230) (L 42013 72 64) (L 42015 107 804);
  Path (L 41975 5 1107) (L 41976 24 102) (L 42011 71 32) (L 42012 103 1057);
  Path (L 41973 5 979) (L 41974 23 1003) (L 42010 70 0) (L 42010 70 0)].
Definition lines93 := [
  Path (L 42084 7 508) (L 42085 25 1022) (L 42120 93 27) (L 42121 190 652);
  Path (L 42082 7 380) (L 42083 25 894) (L 42118 91 33) (L 42119 189 104);
  Path (L 42080 7 252) (L 42081 25 766) (L 42116 90 1) (L 42117 163 307);
  Path (L 42078 7 124) (L 42079 25 638) (L 42114 88 65) (L 42115 162 179);
  Path (L 42076 6 1415) (L 42077 25 510) (L 42112 87 33) (L 42113 161 233);
  Path (L 42074 6 1287) (L 42075 25 382) (L 42110 86 1) (L 42111 160 182);
  Path (L 42072 6 1159) (L 42073 25 254) (L 42108 84 65) (L 42109 157 72);
  Path (L 42068 6 1031) (L 42069 25 126) (L 42106 83 33) (L 42107 155 103);
  Path (L 42066 6 903) (L 42067 24 1127) (L 42104 82 1) (L 42105 133 137);
  Path (L 42064 6 775) (L 42065 24 999) (L 42102 80 65) (L 42103 130 868);
  Path (L 42062 6 647) (L 42063 24 871) (L 42100 79 33) (L 42101 129 445);
  Path (L 42060 6 519) (L 42061 24 743) (L 42097 78 1) (L 42098 123 992);
  Path (L 42058 6 391) (L 42059 24 615) (L 42095 76 65) (L 42096 121 296);
  Path (L 42056 6 263) (L 42057 24 487) (L 42093 75 33) (L 42094 118 299);
  Path (L 42054 6 135) (L 42055 24 359) (L 42091 74 1) (L 42092 114 481);
  Path (L 42052 6 7) (L 42053 24 231) (L 42089 72 65) (L 42090 107 805);
  Path (L 42050 5 1108) (L 42051 24 103) (L 42087 71 33) (L 42088 103 1058);
  Path (L 42048 5 980) (L 42049 23 1004) (L 42086 70 1) (L 42086 70 1)].
Definition lines94 := [
  Path (L 42159 7 509) (L 42160 25 1023) (L 42196 93 29) (L 42197 190 653);
  Path (L 42157 7 381) (L 42158 25 895) (L 42194 91 34) (L 42195 189 105);
  Path (L 42154 7 253) (L 42156 25 767) (L 42192 90 2) (L 42193 163 308);
  Path (L 42152 7 125) (L 42153 25 639) (L 42190 88 66) (L 42191 162 180);
  Path (L 42150 6 1416) (L 42151 25 511) (L 42188 87 34) (L 42189 161 234);
  Path (L 42148 6 1288) (L 42149 25 383) (L 42186 86 2) (L 42187 160 183);
  Path (L 42146 6 1160) (L 42147 25 255) (L 42183 84 66) (L 42185 157 73);
  Path (L 42144 6 1032) (L 42145 25 127) (L 42181 83 34) (L 42182 155 104);
  Path (L 42142 6 904) (L 42143 24 1128) (L 42179 82 2) (L 42180 133 138);
  Path (L 42140 6 776) (L 42141 24 1000) (L 42177 80 66) (L 42178 130 869);
  Path (L 42138 6 648) (L 42139 24 872) (L 42175 79 34) (L 42176 129 446);
  Path (L 42136 6 520) (L 42137 24 744) (L 42173 78 2) (L 42174 123 993);
  Path (L 42134 6 392) (L 42135 24 616) (L 42171 76 66) (L 42172 121 297);
  Path (L 42132 6 264) (L 42133 24 488) (L 42169 75 34) (L 42170 118 300);
  Path (L 42130 6 136) (L 42131 24 360) (L 42167 74 2) (L 42168 114 482);
  Path (L 42128 6 8) (L 42129 24 232) (L 42165 72 66) (L 42166 107 806);
  Path (L 42126 5 1109) (L 42127 24 104) (L 42162 71 34) (L 42164 103 1059);
  Path (L 42123 5 981) (L 42125 23 1005) (L 42161 70 2) (L 42161 70 2)].
Definition lines95 := [
  Path (L 42234 7 510) (L 42235 25 1024) (L 42271 93 31) (L 42272 190 654);
  Path (L 42232 7 382) (L 42233 25 896) (L 42269 91 35) (L 42270 189 106);
  Path (L 42230 7 254) (L 42231 25 768) (L 42266 90 3) (L 42267 163 309);
  Path (L 42228 7 126) (L 42229 25 640) (L 42264 88 67) (L 42265 162 181);
  Path (L 42226 6 1417) (L 42227 25 512) (L 42262 87 35) (L 42263 161 235);
  Path (L 42224 6 1289) (L 42225 25 384) (L 42260 86 3) (L 42261 160 184);
  Path (L 42222 6 1161) (L 42223 25 256) (L 42258 84 67) (L 42259 157 74);
  Path (L 42220 6 1033) (L 42221 25 128) (L 42256 83 35) (L 42257 155 105);
  Path (L 42218 6 905) (L 42219 25 0) (L 42254 82 3) (L 42255 133 139);
  Path (L 42216 6 777) (L 42217 24 1001) (L 42252 80 67) (L 42253 130 870);
  Path (L 42214 6 649) (L 42215 24 873) (L 42250 79 35) (L 42251 129 447);
  Path (L 42212 6 521) (L 42213 24 745) (L 42248 78 3) (L 42249 123 994);
  Path (L 42210 6 393) (L 42211 24 617) (L 42246 76 67) (L 42247 121 298);
  Path (L 42207 6 265) (L 42208 24 489) (L 42244 75 35) (L 42245 118 301);
  Path (L 42205 6 137) (L 42206 24 361) (L 42242 74 3) (L 42243 114 483);
  Path (L 42203 6 9) (L 42204 24 233) (L 42240 72 67) (L 42241 107 807);
  Path (L 42201 5 1110) (L 42202 24 105) (L 42238 71 35) (L 42239 103 1060);
  Path (L 42199 5 982) (L 42200 23 1006) (L 42236 70 3) (L 42236 70 3)].
Local Lemma checked :
  ArbCheck.verified 92%nat lines92 /\
  ArbCheck.verified 93%nat lines93 /\
  ArbCheck.verified 94%nat lines94 /\
  ArbCheck.verified 95%nat lines95.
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
Lemma cert92 : exists r, nth_error PrfUpdate.rows 92 = Some r /\ wiring 92 r lines92.
Proof. exact (proj1 checked). Qed.
Lemma cert93 : exists r, nth_error PrfUpdate.rows 93 = Some r /\ wiring 93 r lines93.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert94 : exists r, nth_error PrfUpdate.rows 94 = Some r /\ wiring 94 r lines94.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert95 : exists r, nth_error PrfUpdate.rows 95 = Some r /\ wiring 95 r lines95.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows23.
