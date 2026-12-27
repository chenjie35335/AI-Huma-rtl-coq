From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows20.
Definition lines80 := [
  Path (L 41100 7 495) (L 41102 25 1009) (L 41137 93 1) (L 41138 190 639);
  Path (L 41098 7 367) (L 41099 25 881) (L 41135 91 20) (L 41136 189 91);
  Path (L 41096 7 239) (L 41097 25 753) (L 41133 89 84) (L 41134 163 294);
  Path (L 41094 7 111) (L 41095 25 625) (L 41131 88 52) (L 41132 162 166);
  Path (L 41092 6 1402) (L 41093 25 497) (L 41129 87 20) (L 41130 161 220);
  Path (L 41090 6 1274) (L 41091 25 369) (L 41127 85 84) (L 41128 160 169);
  Path (L 41088 6 1146) (L 41089 25 241) (L 41125 84 52) (L 41126 157 59);
  Path (L 41086 6 1018) (L 41087 25 113) (L 41123 83 20) (L 41124 155 90);
  Path (L 41084 6 890) (L 41085 24 1114) (L 41121 81 84) (L 41122 133 124);
  Path (L 41082 6 762) (L 41083 24 986) (L 41118 80 52) (L 41120 130 855);
  Path (L 41079 6 634) (L 41081 24 858) (L 41116 79 20) (L 41117 129 432);
  Path (L 41077 6 506) (L 41078 24 730) (L 41114 77 84) (L 41115 123 979);
  Path (L 41075 6 378) (L 41076 24 602) (L 41112 76 52) (L 41113 121 283);
  Path (L 41073 6 250) (L 41074 24 474) (L 41110 75 20) (L 41111 118 286);
  Path (L 41071 6 122) (L 41072 24 346) (L 41108 73 84) (L 41109 114 468);
  Path (L 41069 5 1223) (L 41070 24 218) (L 41106 72 52) (L 41107 107 792);
  Path (L 41067 5 1095) (L 41068 24 90) (L 41104 71 20) (L 41105 103 1045);
  Path (L 41065 5 967) (L 41066 23 991) (L 41103 69 118) (L 41103 69 118)].
Definition lines81 := [
  Path (L 41177 7 496) (L 41178 25 1010) (L 41213 93 3) (L 41214 190 640);
  Path (L 41174 7 368) (L 41175 25 882) (L 41211 91 21) (L 41212 189 92);
  Path (L 41172 7 240) (L 41173 25 754) (L 41209 89 85) (L 41210 163 295);
  Path (L 41170 7 112) (L 41171 25 626) (L 41207 88 53) (L 41208 162 167);
  Path (L 41168 6 1403) (L 41169 25 498) (L 41205 87 21) (L 41206 161 221);
  Path (L 41166 6 1275) (L 41167 25 370) (L 41203 85 85) (L 41204 160 170);
  Path (L 41164 6 1147) (L 41165 25 242) (L 41201 84 53) (L 41202 157 60);
  Path (L 41162 6 1019) (L 41163 25 114) (L 41199 83 21) (L 41200 155 91);
  Path (L 41160 6 891) (L 41161 24 1115) (L 41197 81 85) (L 41198 133 125);
  Path (L 41158 6 763) (L 41159 24 987) (L 41195 80 53) (L 41196 130 856);
  Path (L 41156 6 635) (L 41157 24 859) (L 41192 79 21) (L 41193 129 433);
  Path (L 41153 6 507) (L 41154 24 731) (L 41190 77 85) (L 41191 123 980);
  Path (L 41151 6 379) (L 41152 24 603) (L 41188 76 53) (L 41189 121 284);
  Path (L 41149 6 251) (L 41150 24 475) (L 41186 75 21) (L 41187 118 287);
  Path (L 41147 6 123) (L 41148 24 347) (L 41184 73 85) (L 41185 114 469);
  Path (L 41145 5 1224) (L 41146 24 219) (L 41182 72 53) (L 41183 107 793);
  Path (L 41143 5 1096) (L 41144 24 91) (L 41180 71 21) (L 41181 103 1046);
  Path (L 41141 5 968) (L 41142 23 992) (L 41179 69 119) (L 41179 69 119)].
Definition lines82 := [
  Path (L 41253 7 497) (L 41254 25 1011) (L 41289 93 5) (L 41291 190 641);
  Path (L 41250 7 369) (L 41252 25 883) (L 41287 91 22) (L 41288 189 93);
  Path (L 41248 7 241) (L 41249 25 755) (L 41285 89 86) (L 41286 163 296);
  Path (L 41246 7 113) (L 41247 25 627) (L 41283 88 54) (L 41284 162 168);
  Path (L 41244 6 1404) (L 41245 25 499) (L 41281 87 22) (L 41282 161 222);
  Path (L 41242 6 1276) (L 41243 25 371) (L 41279 85 86) (L 41280 160 171);
  Path (L 41240 6 1148) (L 41241 25 243) (L 41277 84 54) (L 41278 157 61);
  Path (L 41238 6 1020) (L 41239 25 115) (L 41275 83 22) (L 41276 155 92);
  Path (L 41236 6 892) (L 41237 24 1116) (L 41273 81 86) (L 41274 133 126);
  Path (L 41234 6 764) (L 41235 24 988) (L 41271 80 54) (L 41272 130 857);
  Path (L 41232 6 636) (L 41233 24 860) (L 41268 79 22) (L 41270 129 434);
  Path (L 41229 6 508) (L 41231 24 732) (L 41266 77 86) (L 41267 123 981);
  Path (L 41227 6 380) (L 41228 24 604) (L 41264 76 54) (L 41265 121 285);
  Path (L 41225 6 252) (L 41226 24 476) (L 41262 75 22) (L 41263 118 288);
  Path (L 41223 6 124) (L 41224 24 348) (L 41260 73 86) (L 41261 114 470);
  Path (L 41221 5 1225) (L 41222 24 220) (L 41258 72 54) (L 41259 107 794);
  Path (L 41219 5 1097) (L 41220 24 92) (L 41256 71 22) (L 41257 103 1047);
  Path (L 41217 5 969) (L 41218 23 993) (L 41255 69 120) (L 41255 69 120)].
Definition lines83 := [
  Path (L 41329 7 498) (L 41330 25 1012) (L 41366 93 7) (L 41367 190 642);
  Path (L 41327 7 370) (L 41328 25 884) (L 41363 91 23) (L 41364 189 94);
  Path (L 41324 7 242) (L 41325 25 756) (L 41361 89 87) (L 41362 163 297);
  Path (L 41322 7 114) (L 41323 25 628) (L 41359 88 55) (L 41360 162 169);
  Path (L 41320 6 1405) (L 41321 25 500) (L 41357 87 23) (L 41358 161 223);
  Path (L 41318 6 1277) (L 41319 25 372) (L 41355 85 87) (L 41356 160 172);
  Path (L 41316 6 1149) (L 41317 25 244) (L 41353 84 55) (L 41354 157 62);
  Path (L 41314 6 1021) (L 41315 25 116) (L 41351 83 23) (L 41352 155 93);
  Path (L 41312 6 893) (L 41313 24 1117) (L 41349 81 87) (L 41350 133 127);
  Path (L 41310 6 765) (L 41311 24 989) (L 41347 80 55) (L 41348 130 858);
  Path (L 41308 6 637) (L 41309 24 861) (L 41345 79 23) (L 41346 129 435);
  Path (L 41306 6 509) (L 41307 24 733) (L 41342 77 87) (L 41343 123 982);
  Path (L 41303 6 381) (L 41304 24 605) (L 41340 76 55) (L 41341 121 286);
  Path (L 41301 6 253) (L 41302 24 477) (L 41338 75 23) (L 41339 118 289);
  Path (L 41299 6 125) (L 41300 24 349) (L 41336 73 87) (L 41337 114 471);
  Path (L 41297 5 1226) (L 41298 24 221) (L 41334 72 55) (L 41335 107 795);
  Path (L 41295 5 1098) (L 41296 24 93) (L 41332 71 23) (L 41333 103 1048);
  Path (L 41293 5 970) (L 41294 23 994) (L 41331 69 121) (L 41331 69 121)].
Local Lemma checked :
  ArbCheck.verified 80%nat lines80 /\
  ArbCheck.verified 81%nat lines81 /\
  ArbCheck.verified 82%nat lines82 /\
  ArbCheck.verified 83%nat lines83.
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
Lemma cert80 : exists r, nth_error PrfUpdate.rows 80 = Some r /\ wiring 80 r lines80.
Proof. exact (proj1 checked). Qed.
Lemma cert81 : exists r, nth_error PrfUpdate.rows 81 = Some r /\ wiring 81 r lines81.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert82 : exists r, nth_error PrfUpdate.rows 82 = Some r /\ wiring 82 r lines82.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert83 : exists r, nth_error PrfUpdate.rows 83 = Some r /\ wiring 83 r lines83.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows20.
