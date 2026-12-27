From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows13.
Definition lines52 := [
  Path (L 38992 7 467) (L 38993 25 981) (L 39030 92 68) (L 39031 190 611);
  Path (L 38990 7 339) (L 38991 25 853) (L 39028 90 88) (L 39029 189 63);
  Path (L 38988 7 211) (L 38989 25 725) (L 39026 89 56) (L 39027 163 266);
  Path (L 38986 7 83) (L 38987 25 597) (L 39024 88 24) (L 39025 162 138);
  Path (L 38984 6 1374) (L 38985 25 469) (L 39022 86 88) (L 39023 161 192);
  Path (L 38982 6 1246) (L 38983 25 341) (L 39019 85 56) (L 39021 160 141);
  Path (L 38979 6 1118) (L 38981 25 213) (L 39017 84 24) (L 39018 157 31);
  Path (L 38977 6 990) (L 38978 25 85) (L 39015 82 88) (L 39016 155 62);
  Path (L 38975 6 862) (L 38976 24 1086) (L 39013 81 56) (L 39014 133 96);
  Path (L 38973 6 734) (L 38974 24 958) (L 39011 80 24) (L 39012 130 827);
  Path (L 38971 6 606) (L 38972 24 830) (L 39009 78 88) (L 39010 129 404);
  Path (L 38969 6 478) (L 38970 24 702) (L 39007 77 56) (L 39008 123 951);
  Path (L 38967 6 350) (L 38968 24 574) (L 39005 76 24) (L 39006 121 255);
  Path (L 38965 6 222) (L 38966 24 446) (L 39003 74 88) (L 39004 118 258);
  Path (L 38963 6 94) (L 38964 24 318) (L 39001 73 56) (L 39002 114 440);
  Path (L 38961 5 1195) (L 38962 24 190) (L 38997 72 24) (L 39000 107 764);
  Path (L 38958 5 1067) (L 38960 24 62) (L 38995 70 88) (L 38996 103 1017);
  Path (L 38956 5 939) (L 38957 23 963) (L 38994 69 90) (L 38994 69 90)].
Definition lines53 := [
  Path (L 39069 7 468) (L 39070 25 982) (L 39107 92 70) (L 39108 190 612);
  Path (L 39067 7 340) (L 39068 25 854) (L 39105 90 89) (L 39106 189 64);
  Path (L 39065 7 212) (L 39066 25 726) (L 39103 89 57) (L 39104 163 267);
  Path (L 39063 7 84) (L 39064 25 598) (L 39101 88 25) (L 39102 162 139);
  Path (L 39061 6 1375) (L 39062 25 470) (L 39099 86 89) (L 39100 161 193);
  Path (L 39059 6 1247) (L 39060 25 342) (L 39097 85 57) (L 39098 160 142);
  Path (L 39057 6 1119) (L 39058 25 214) (L 39093 84 25) (L 39094 157 32);
  Path (L 39054 6 991) (L 39055 25 86) (L 39091 82 89) (L 39092 155 63);
  Path (L 39052 6 863) (L 39053 24 1087) (L 39089 81 57) (L 39090 133 97);
  Path (L 39050 6 735) (L 39051 24 959) (L 39087 80 25) (L 39088 130 828);
  Path (L 39048 6 607) (L 39049 24 831) (L 39085 78 89) (L 39086 129 405);
  Path (L 39046 6 479) (L 39047 24 703) (L 39083 77 57) (L 39084 123 952);
  Path (L 39044 6 351) (L 39045 24 575) (L 39081 76 25) (L 39082 121 256);
  Path (L 39042 6 223) (L 39043 24 447) (L 39079 74 89) (L 39080 118 259);
  Path (L 39040 6 95) (L 39041 24 319) (L 39077 73 57) (L 39078 114 441);
  Path (L 39038 5 1196) (L 39039 24 191) (L 39075 72 25) (L 39076 107 765);
  Path (L 39036 5 1068) (L 39037 24 63) (L 39072 70 89) (L 39073 103 1018);
  Path (L 39033 5 940) (L 39034 23 964) (L 39071 69 91) (L 39071 69 91)].
Definition lines54 := [
  Path (L 39145 7 469) (L 39146 25 983) (L 39181 92 72) (L 39182 190 613);
  Path (L 39143 7 341) (L 39144 25 855) (L 39179 90 90) (L 39180 189 65);
  Path (L 39141 7 213) (L 39142 25 727) (L 39177 89 58) (L 39178 163 268);
  Path (L 39139 7 85) (L 39140 25 599) (L 39175 88 26) (L 39176 162 140);
  Path (L 39137 6 1376) (L 39138 25 471) (L 39173 86 90) (L 39174 161 194);
  Path (L 39135 6 1248) (L 39136 25 343) (L 39171 85 58) (L 39172 160 143);
  Path (L 39133 6 1120) (L 39134 25 215) (L 39169 84 26) (L 39170 157 33);
  Path (L 39130 6 992) (L 39132 25 87) (L 39167 82 90) (L 39168 155 64);
  Path (L 39128 6 864) (L 39129 24 1088) (L 39165 81 58) (L 39166 133 98);
  Path (L 39126 6 736) (L 39127 24 960) (L 39163 80 26) (L 39164 130 829);
  Path (L 39124 6 608) (L 39125 24 832) (L 39161 78 90) (L 39162 129 406);
  Path (L 39122 6 480) (L 39123 24 704) (L 39158 77 58) (L 39160 123 953);
  Path (L 39120 6 352) (L 39121 24 576) (L 39156 76 26) (L 39157 121 257);
  Path (L 39118 6 224) (L 39119 24 448) (L 39154 74 90) (L 39155 118 260);
  Path (L 39116 6 96) (L 39117 24 320) (L 39152 73 58) (L 39153 114 442);
  Path (L 39114 5 1197) (L 39115 24 192) (L 39150 72 26) (L 39151 107 766);
  Path (L 39112 5 1069) (L 39113 24 64) (L 39148 70 90) (L 39149 103 1019);
  Path (L 39110 5 941) (L 39111 23 965) (L 39147 69 92) (L 39147 69 92)].
Definition lines55 := [
  Path (L 39220 7 470) (L 39221 25 984) (L 39256 92 74) (L 39257 190 614);
  Path (L 39218 7 342) (L 39219 25 856) (L 39254 90 91) (L 39255 189 66);
  Path (L 39216 7 214) (L 39217 25 728) (L 39252 89 59) (L 39253 163 269);
  Path (L 39213 7 86) (L 39214 25 600) (L 39250 88 27) (L 39251 162 141);
  Path (L 39211 6 1377) (L 39212 25 472) (L 39248 86 91) (L 39249 161 195);
  Path (L 39209 6 1249) (L 39210 25 344) (L 39246 85 59) (L 39247 160 144);
  Path (L 39207 6 1121) (L 39208 25 216) (L 39244 84 27) (L 39245 157 34);
  Path (L 39205 6 993) (L 39206 25 88) (L 39241 82 91) (L 39242 155 65);
  Path (L 39203 6 865) (L 39204 24 1089) (L 39239 81 59) (L 39240 133 99);
  Path (L 39201 6 737) (L 39202 24 961) (L 39237 80 27) (L 39238 130 830);
  Path (L 39199 6 609) (L 39200 24 833) (L 39235 78 91) (L 39236 129 407);
  Path (L 39197 6 481) (L 39198 24 705) (L 39233 77 59) (L 39234 123 954);
  Path (L 39195 6 353) (L 39196 24 577) (L 39231 76 27) (L 39232 121 258);
  Path (L 39193 6 225) (L 39194 24 449) (L 39229 74 91) (L 39230 118 261);
  Path (L 39191 6 97) (L 39192 24 321) (L 39227 73 59) (L 39228 114 443);
  Path (L 39189 5 1198) (L 39190 24 193) (L 39225 72 27) (L 39226 107 767);
  Path (L 39187 5 1070) (L 39188 24 65) (L 39223 70 91) (L 39224 103 1020);
  Path (L 39185 5 942) (L 39186 23 966) (L 39222 69 93) (L 39222 69 93)].
Local Lemma checked :
  ArbCheck.verified 52%nat lines52 /\
  ArbCheck.verified 53%nat lines53 /\
  ArbCheck.verified 54%nat lines54 /\
  ArbCheck.verified 55%nat lines55.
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
Lemma cert52 : exists r, nth_error PrfUpdate.rows 52 = Some r /\ wiring 52 r lines52.
Proof. exact (proj1 checked). Qed.
Lemma cert53 : exists r, nth_error PrfUpdate.rows 53 = Some r /\ wiring 53 r lines53.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert54 : exists r, nth_error PrfUpdate.rows 54 = Some r /\ wiring 54 r lines54.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert55 : exists r, nth_error PrfUpdate.rows 55 = Some r /\ wiring 55 r lines55.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows13.
