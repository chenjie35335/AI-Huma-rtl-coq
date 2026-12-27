From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows10.
Definition lines40 := [
  Path (L 38082 7 455) (L 38084 25 969) (L 38119 92 44) (L 38120 190 599);
  Path (L 38080 7 327) (L 38081 25 841) (L 38117 90 76) (L 38118 189 51);
  Path (L 38078 7 199) (L 38079 25 713) (L 38115 89 44) (L 38116 163 254);
  Path (L 38076 7 71) (L 38077 25 585) (L 38113 88 12) (L 38114 162 126);
  Path (L 38074 6 1362) (L 38075 25 457) (L 38110 86 76) (L 38112 161 180);
  Path (L 38072 6 1234) (L 38073 25 329) (L 38108 85 44) (L 38109 160 129);
  Path (L 38070 6 1106) (L 38071 25 201) (L 38106 84 12) (L 38107 157 19);
  Path (L 38068 6 978) (L 38069 25 73) (L 38104 82 76) (L 38105 155 50);
  Path (L 38066 6 850) (L 38067 24 1074) (L 38102 81 44) (L 38103 133 84);
  Path (L 38064 6 722) (L 38065 24 946) (L 38100 80 12) (L 38101 130 815);
  Path (L 38062 6 594) (L 38063 24 818) (L 38098 78 76) (L 38099 129 392);
  Path (L 38060 6 466) (L 38061 24 690) (L 38096 77 44) (L 38097 123 939);
  Path (L 38058 6 338) (L 38059 24 562) (L 38094 76 12) (L 38095 121 243);
  Path (L 38056 6 210) (L 38057 24 434) (L 38092 74 76) (L 38093 118 246);
  Path (L 38054 6 82) (L 38055 24 306) (L 38090 73 44) (L 38091 114 428);
  Path (L 38051 5 1183) (L 38053 24 178) (L 38088 72 12) (L 38089 107 752);
  Path (L 38049 5 1055) (L 38050 24 50) (L 38086 70 76) (L 38087 103 1005);
  Path (L 38047 5 927) (L 38048 23 951) (L 38085 69 78) (L 38085 69 78)].
Definition lines41 := [
  Path (L 38157 7 456) (L 38158 25 970) (L 38193 92 46) (L 38194 190 600);
  Path (L 38155 7 328) (L 38156 25 842) (L 38191 90 77) (L 38192 189 52);
  Path (L 38153 7 200) (L 38154 25 714) (L 38189 89 45) (L 38190 163 255);
  Path (L 38151 7 72) (L 38152 25 586) (L 38187 88 13) (L 38188 162 127);
  Path (L 38149 6 1363) (L 38150 25 458) (L 38185 86 77) (L 38186 161 181);
  Path (L 38147 6 1235) (L 38148 25 330) (L 38183 85 45) (L 38184 160 130);
  Path (L 38145 6 1107) (L 38146 25 202) (L 38181 84 13) (L 38182 157 20);
  Path (L 38143 6 979) (L 38144 25 74) (L 38179 82 77) (L 38180 155 51);
  Path (L 38141 6 851) (L 38142 24 1075) (L 38177 81 45) (L 38178 133 85);
  Path (L 38139 6 723) (L 38140 24 947) (L 38175 80 13) (L 38176 130 816);
  Path (L 38137 6 595) (L 38138 24 819) (L 38173 78 77) (L 38174 129 393);
  Path (L 38134 6 467) (L 38135 24 691) (L 38171 77 45) (L 38172 123 940);
  Path (L 38132 6 339) (L 38133 24 563) (L 38169 76 13) (L 38170 121 244);
  Path (L 38130 6 211) (L 38131 24 435) (L 38167 74 77) (L 38168 118 247);
  Path (L 38128 6 83) (L 38129 24 307) (L 38165 73 45) (L 38166 114 429);
  Path (L 38126 5 1184) (L 38127 24 179) (L 38162 72 13) (L 38163 107 753);
  Path (L 38124 5 1056) (L 38125 24 51) (L 38160 70 77) (L 38161 103 1006);
  Path (L 38122 5 928) (L 38123 23 952) (L 38159 69 79) (L 38159 69 79)].
Definition lines42 := [
  Path (L 38232 7 457) (L 38233 25 971) (L 38268 92 48) (L 38269 190 601);
  Path (L 38230 7 329) (L 38231 25 843) (L 38266 90 78) (L 38267 189 53);
  Path (L 38228 7 201) (L 38229 25 715) (L 38264 89 46) (L 38265 163 256);
  Path (L 38226 7 73) (L 38227 25 587) (L 38262 88 14) (L 38263 162 128);
  Path (L 38224 6 1364) (L 38225 25 459) (L 38260 86 78) (L 38261 161 182);
  Path (L 38222 6 1236) (L 38223 25 331) (L 38258 85 46) (L 38259 160 131);
  Path (L 38219 6 1108) (L 38221 25 203) (L 38256 84 14) (L 38257 157 21);
  Path (L 38217 6 980) (L 38218 25 75) (L 38254 82 78) (L 38255 155 52);
  Path (L 38215 6 852) (L 38216 24 1076) (L 38252 81 46) (L 38253 133 86);
  Path (L 38213 6 724) (L 38214 24 948) (L 38250 80 14) (L 38251 130 817);
  Path (L 38211 6 596) (L 38212 24 820) (L 38247 78 78) (L 38249 129 394);
  Path (L 38209 6 468) (L 38210 24 692) (L 38245 77 46) (L 38246 123 941);
  Path (L 38207 6 340) (L 38208 24 564) (L 38243 76 14) (L 38244 121 245);
  Path (L 38205 6 212) (L 38206 24 436) (L 38241 74 78) (L 38242 118 248);
  Path (L 38203 6 84) (L 38204 24 308) (L 38239 73 46) (L 38240 114 430);
  Path (L 38201 5 1185) (L 38202 24 180) (L 38237 72 14) (L 38238 107 754);
  Path (L 38199 5 1057) (L 38200 24 52) (L 38235 70 78) (L 38236 103 1007);
  Path (L 38197 5 929) (L 38198 23 953) (L 38234 69 80) (L 38234 69 80)].
Definition lines43 := [
  Path (L 38307 7 458) (L 38308 25 972) (L 38343 92 50) (L 38344 190 602);
  Path (L 38305 7 330) (L 38306 25 844) (L 38341 90 79) (L 38342 189 54);
  Path (L 38302 7 202) (L 38303 25 716) (L 38339 89 47) (L 38340 163 257);
  Path (L 38300 7 74) (L 38301 25 588) (L 38337 88 15) (L 38338 162 129);
  Path (L 38298 6 1365) (L 38299 25 460) (L 38335 86 79) (L 38336 161 183);
  Path (L 38296 6 1237) (L 38297 25 332) (L 38333 85 47) (L 38334 160 132);
  Path (L 38294 6 1109) (L 38295 25 204) (L 38330 84 15) (L 38331 157 22);
  Path (L 38292 6 981) (L 38293 25 76) (L 38328 82 79) (L 38329 155 53);
  Path (L 38290 6 853) (L 38291 24 1077) (L 38326 81 47) (L 38327 133 87);
  Path (L 38288 6 725) (L 38289 24 949) (L 38324 80 15) (L 38325 130 818);
  Path (L 38286 6 597) (L 38287 24 821) (L 38322 78 79) (L 38323 129 395);
  Path (L 38284 6 469) (L 38285 24 693) (L 38320 77 47) (L 38321 123 942);
  Path (L 38282 6 341) (L 38283 24 565) (L 38318 76 15) (L 38319 121 246);
  Path (L 38280 6 213) (L 38281 24 437) (L 38316 74 79) (L 38317 118 249);
  Path (L 38278 6 85) (L 38279 24 309) (L 38314 73 47) (L 38315 114 431);
  Path (L 38276 5 1186) (L 38277 24 181) (L 38312 72 15) (L 38313 107 755);
  Path (L 38274 5 1058) (L 38275 24 53) (L 38310 70 79) (L 38311 103 1008);
  Path (L 38271 5 930) (L 38272 23 954) (L 38309 69 81) (L 38309 69 81)].
Local Lemma checked :
  ArbCheck.verified 40%nat lines40 /\
  ArbCheck.verified 41%nat lines41 /\
  ArbCheck.verified 42%nat lines42 /\
  ArbCheck.verified 43%nat lines43.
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
Lemma cert40 : exists r, nth_error PrfUpdate.rows 40 = Some r /\ wiring 40 r lines40.
Proof. exact (proj1 checked). Qed.
Lemma cert41 : exists r, nth_error PrfUpdate.rows 41 = Some r /\ wiring 41 r lines41.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert42 : exists r, nth_error PrfUpdate.rows 42 = Some r /\ wiring 42 r lines42.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert43 : exists r, nth_error PrfUpdate.rows 43 = Some r /\ wiring 43 r lines43.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows10.
