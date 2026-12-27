From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows07.
Definition lines28 := [
  Path (L 37182 7 443) (L 37183 25 957) (L 37218 92 20) (L 37219 190 587);
  Path (L 37180 7 315) (L 37181 25 829) (L 37216 90 64) (L 37217 189 39);
  Path (L 37178 7 187) (L 37179 25 701) (L 37214 89 32) (L 37215 163 242);
  Path (L 37176 7 59) (L 37177 25 573) (L 37212 88 0) (L 37213 162 114);
  Path (L 37174 6 1350) (L 37175 25 445) (L 37210 86 64) (L 37211 161 168);
  Path (L 37172 6 1222) (L 37173 25 317) (L 37208 85 32) (L 37209 160 117);
  Path (L 37170 6 1094) (L 37171 25 189) (L 37206 84 0) (L 37207 157 7);
  Path (L 37168 6 966) (L 37169 25 61) (L 37204 82 64) (L 37205 155 38);
  Path (L 37166 6 838) (L 37167 24 1062) (L 37202 81 32) (L 37203 133 72);
  Path (L 37163 6 710) (L 37165 24 934) (L 37200 80 0) (L 37201 130 803);
  Path (L 37161 6 582) (L 37162 24 806) (L 37198 78 64) (L 37199 129 380);
  Path (L 37159 6 454) (L 37160 24 678) (L 37196 77 32) (L 37197 123 927);
  Path (L 37157 6 326) (L 37158 24 550) (L 37194 76 0) (L 37195 121 231);
  Path (L 37155 6 198) (L 37156 24 422) (L 37191 74 64) (L 37193 118 234);
  Path (L 37153 6 70) (L 37154 24 294) (L 37189 73 32) (L 37190 114 416);
  Path (L 37151 5 1171) (L 37152 24 166) (L 37187 72 0) (L 37188 107 740);
  Path (L 37149 5 1043) (L 37150 24 38) (L 37185 70 64) (L 37186 103 993);
  Path (L 37147 5 915) (L 37148 23 939) (L 37184 69 66) (L 37184 69 66)].
Definition lines29 := [
  Path (L 37257 7 444) (L 37258 25 958) (L 37293 92 22) (L 37294 190 588);
  Path (L 37255 7 316) (L 37256 25 830) (L 37291 90 65) (L 37292 189 40);
  Path (L 37253 7 188) (L 37254 25 702) (L 37289 89 33) (L 37290 163 243);
  Path (L 37251 7 60) (L 37252 25 574) (L 37287 88 1) (L 37288 162 115);
  Path (L 37249 6 1351) (L 37250 25 446) (L 37285 86 65) (L 37286 161 169);
  Path (L 37246 6 1223) (L 37247 25 318) (L 37283 85 33) (L 37284 160 118);
  Path (L 37244 6 1095) (L 37245 25 190) (L 37281 84 1) (L 37282 157 8);
  Path (L 37242 6 967) (L 37243 25 62) (L 37279 82 65) (L 37280 155 39);
  Path (L 37240 6 839) (L 37241 24 1063) (L 37277 81 33) (L 37278 133 73);
  Path (L 37238 6 711) (L 37239 24 935) (L 37274 80 1) (L 37275 130 804);
  Path (L 37236 6 583) (L 37237 24 807) (L 37272 78 65) (L 37273 129 381);
  Path (L 37234 6 455) (L 37235 24 679) (L 37270 77 33) (L 37271 123 928);
  Path (L 37232 6 327) (L 37233 24 551) (L 37268 76 1) (L 37269 121 232);
  Path (L 37230 6 199) (L 37231 24 423) (L 37266 74 65) (L 37267 118 235);
  Path (L 37228 6 71) (L 37229 24 295) (L 37264 73 33) (L 37265 114 417);
  Path (L 37226 5 1172) (L 37227 24 167) (L 37262 72 1) (L 37263 107 741);
  Path (L 37224 5 1044) (L 37225 24 39) (L 37260 70 65) (L 37261 103 994);
  Path (L 37222 5 916) (L 37223 23 940) (L 37259 69 67) (L 37259 69 67)].
Definition lines30 := [
  Path (L 37331 7 445) (L 37333 25 959) (L 37368 92 24) (L 37369 190 589);
  Path (L 37329 7 317) (L 37330 25 831) (L 37366 90 66) (L 37367 189 41);
  Path (L 37327 7 189) (L 37328 25 703) (L 37364 89 34) (L 37365 163 244);
  Path (L 37325 7 61) (L 37326 25 575) (L 37362 88 2) (L 37363 162 116);
  Path (L 37323 6 1352) (L 37324 25 447) (L 37359 86 66) (L 37361 161 170);
  Path (L 37321 6 1224) (L 37322 25 319) (L 37357 85 34) (L 37358 160 119);
  Path (L 37319 6 1096) (L 37320 25 191) (L 37355 84 2) (L 37356 157 9);
  Path (L 37317 6 968) (L 37318 25 63) (L 37353 82 66) (L 37354 155 40);
  Path (L 37315 6 840) (L 37316 24 1064) (L 37351 81 34) (L 37352 133 74);
  Path (L 37313 6 712) (L 37314 24 936) (L 37349 80 2) (L 37350 130 805);
  Path (L 37311 6 584) (L 37312 24 808) (L 37347 78 66) (L 37348 129 382);
  Path (L 37309 6 456) (L 37310 24 680) (L 37345 77 34) (L 37346 123 929);
  Path (L 37307 6 328) (L 37308 24 552) (L 37343 76 2) (L 37344 121 233);
  Path (L 37305 6 200) (L 37306 24 424) (L 37341 74 66) (L 37342 118 236);
  Path (L 37303 6 72) (L 37304 24 296) (L 37339 73 34) (L 37340 114 418);
  Path (L 37300 5 1173) (L 37302 24 168) (L 37337 72 2) (L 37338 107 742);
  Path (L 37298 5 1045) (L 37299 24 40) (L 37335 70 66) (L 37336 103 995);
  Path (L 37296 5 917) (L 37297 23 941) (L 37334 69 68) (L 37334 69 68)].
Definition lines31 := [
  Path (L 37406 7 446) (L 37407 25 960) (L 37443 92 26) (L 37444 190 590);
  Path (L 37404 7 318) (L 37405 25 832) (L 37441 90 67) (L 37442 189 42);
  Path (L 37402 7 190) (L 37403 25 704) (L 37439 89 35) (L 37440 163 245);
  Path (L 37400 7 62) (L 37401 25 576) (L 37437 88 3) (L 37438 162 117);
  Path (L 37398 6 1353) (L 37399 25 448) (L 37435 86 67) (L 37436 161 171);
  Path (L 37396 6 1225) (L 37397 25 320) (L 37433 85 35) (L 37434 160 120);
  Path (L 37394 6 1097) (L 37395 25 192) (L 37431 84 3) (L 37432 157 10);
  Path (L 37392 6 969) (L 37393 25 64) (L 37429 82 67) (L 37430 155 41);
  Path (L 37390 6 841) (L 37391 24 1065) (L 37427 81 35) (L 37428 133 75);
  Path (L 37388 6 713) (L 37389 24 937) (L 37425 80 3) (L 37426 130 806);
  Path (L 37386 6 585) (L 37387 24 809) (L 37423 78 67) (L 37424 129 383);
  Path (L 37383 6 457) (L 37384 24 681) (L 37421 77 35) (L 37422 123 930);
  Path (L 37381 6 329) (L 37382 24 553) (L 37419 76 3) (L 37420 121 234);
  Path (L 37379 6 201) (L 37380 24 425) (L 37417 74 67) (L 37418 118 237);
  Path (L 37377 6 73) (L 37378 24 297) (L 37415 73 35) (L 37416 114 419);
  Path (L 37375 5 1174) (L 37376 24 169) (L 37411 72 3) (L 37412 107 743);
  Path (L 37373 5 1046) (L 37374 24 41) (L 37409 70 67) (L 37410 103 996);
  Path (L 37371 5 918) (L 37372 23 942) (L 37408 69 69) (L 37408 69 69)].
Local Lemma checked :
  ArbCheck.verified 28%nat lines28 /\
  ArbCheck.verified 29%nat lines29 /\
  ArbCheck.verified 30%nat lines30 /\
  ArbCheck.verified 31%nat lines31.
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
Lemma cert28 : exists r, nth_error PrfUpdate.rows 28 = Some r /\ wiring 28 r lines28.
Proof. exact (proj1 checked). Qed.
Lemma cert29 : exists r, nth_error PrfUpdate.rows 29 = Some r /\ wiring 29 r lines29.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert30 : exists r, nth_error PrfUpdate.rows 30 = Some r /\ wiring 30 r lines30.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert31 : exists r, nth_error PrfUpdate.rows 31 = Some r /\ wiring 31 r lines31.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows07.
