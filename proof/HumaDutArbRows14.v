From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows14.
Definition lines56 := [
  Path (L 39294 7 471) (L 39295 25 985) (L 39331 92 76) (L 39332 190 615);
  Path (L 39292 7 343) (L 39293 25 857) (L 39329 90 92) (L 39330 189 67);
  Path (L 39290 7 215) (L 39291 25 729) (L 39326 89 60) (L 39328 163 270);
  Path (L 39288 7 87) (L 39289 25 601) (L 39324 88 28) (L 39325 162 142);
  Path (L 39286 6 1378) (L 39287 25 473) (L 39322 86 92) (L 39323 161 196);
  Path (L 39284 6 1250) (L 39285 25 345) (L 39320 85 60) (L 39321 160 145);
  Path (L 39282 6 1122) (L 39283 25 217) (L 39318 84 28) (L 39319 157 35);
  Path (L 39280 6 994) (L 39281 25 89) (L 39316 82 92) (L 39317 155 66);
  Path (L 39278 6 866) (L 39279 24 1090) (L 39314 81 60) (L 39315 133 100);
  Path (L 39276 6 738) (L 39277 24 962) (L 39312 80 28) (L 39313 130 831);
  Path (L 39274 6 610) (L 39275 24 834) (L 39310 78 92) (L 39311 129 408);
  Path (L 39272 6 482) (L 39273 24 706) (L 39308 77 60) (L 39309 123 955);
  Path (L 39270 6 354) (L 39271 24 578) (L 39306 76 28) (L 39307 121 259);
  Path (L 39267 6 226) (L 39269 24 450) (L 39304 74 92) (L 39305 118 262);
  Path (L 39265 6 98) (L 39266 24 322) (L 39302 73 60) (L 39303 114 444);
  Path (L 39263 5 1199) (L 39264 24 194) (L 39300 72 28) (L 39301 107 768);
  Path (L 39261 5 1071) (L 39262 24 66) (L 39298 70 92) (L 39299 103 1021);
  Path (L 39259 5 943) (L 39260 23 967) (L 39296 69 94) (L 39296 69 94)].
Definition lines57 := [
  Path (L 39369 7 472) (L 39370 25 986) (L 39406 92 78) (L 39407 190 616);
  Path (L 39367 7 344) (L 39368 25 858) (L 39404 90 93) (L 39405 189 68);
  Path (L 39365 7 216) (L 39366 25 730) (L 39402 89 61) (L 39403 163 271);
  Path (L 39363 7 88) (L 39364 25 602) (L 39400 88 29) (L 39401 162 143);
  Path (L 39361 6 1379) (L 39362 25 474) (L 39398 86 93) (L 39399 161 197);
  Path (L 39359 6 1251) (L 39360 25 346) (L 39396 85 61) (L 39397 160 146);
  Path (L 39357 6 1123) (L 39358 25 218) (L 39394 84 29) (L 39395 157 36);
  Path (L 39355 6 995) (L 39356 25 90) (L 39392 82 93) (L 39393 155 67);
  Path (L 39353 6 867) (L 39354 24 1091) (L 39390 81 61) (L 39391 133 101);
  Path (L 39350 6 739) (L 39351 24 963) (L 39388 80 29) (L 39389 130 832);
  Path (L 39348 6 611) (L 39349 24 835) (L 39386 78 93) (L 39387 129 409);
  Path (L 39346 6 483) (L 39347 24 707) (L 39384 77 61) (L 39385 123 956);
  Path (L 39344 6 355) (L 39345 24 579) (L 39382 76 29) (L 39383 121 260);
  Path (L 39342 6 227) (L 39343 24 451) (L 39379 74 93) (L 39380 118 263);
  Path (L 39340 6 99) (L 39341 24 323) (L 39377 73 61) (L 39378 114 445);
  Path (L 39338 5 1200) (L 39339 24 195) (L 39375 72 29) (L 39376 107 769);
  Path (L 39336 5 1072) (L 39337 24 67) (L 39373 70 93) (L 39374 103 1022);
  Path (L 39334 5 944) (L 39335 23 968) (L 39372 69 95) (L 39372 69 95)].
Definition lines58 := [
  Path (L 39445 7 473) (L 39446 25 987) (L 39482 92 80) (L 39483 190 617);
  Path (L 39443 7 345) (L 39444 25 859) (L 39480 90 94) (L 39481 189 69);
  Path (L 39441 7 217) (L 39442 25 731) (L 39478 89 62) (L 39479 163 272);
  Path (L 39439 7 89) (L 39440 25 603) (L 39476 88 30) (L 39477 162 144);
  Path (L 39436 6 1380) (L 39438 25 475) (L 39474 86 94) (L 39475 161 198);
  Path (L 39434 6 1252) (L 39435 25 347) (L 39472 85 62) (L 39473 160 147);
  Path (L 39432 6 1124) (L 39433 25 219) (L 39470 84 30) (L 39471 157 37);
  Path (L 39430 6 996) (L 39431 25 91) (L 39468 82 94) (L 39469 155 68);
  Path (L 39428 6 868) (L 39429 24 1092) (L 39464 81 62) (L 39467 133 102);
  Path (L 39426 6 740) (L 39427 24 964) (L 39462 80 30) (L 39463 130 833);
  Path (L 39424 6 612) (L 39425 24 836) (L 39460 78 94) (L 39461 129 410);
  Path (L 39422 6 484) (L 39423 24 708) (L 39458 77 62) (L 39459 123 957);
  Path (L 39420 6 356) (L 39421 24 580) (L 39456 76 30) (L 39457 121 261);
  Path (L 39418 6 228) (L 39419 24 452) (L 39454 74 94) (L 39455 118 264);
  Path (L 39416 6 100) (L 39417 24 324) (L 39452 73 62) (L 39453 114 446);
  Path (L 39414 5 1201) (L 39415 24 196) (L 39450 72 30) (L 39451 107 770);
  Path (L 39412 5 1073) (L 39413 24 68) (L 39448 70 94) (L 39449 103 1023);
  Path (L 39410 5 945) (L 39411 23 969) (L 39447 69 96) (L 39447 69 96)].
Definition lines59 := [
  Path (L 39520 7 474) (L 39521 25 988) (L 39557 92 82) (L 39558 190 618);
  Path (L 39518 7 346) (L 39519 25 860) (L 39555 90 95) (L 39556 189 70);
  Path (L 39516 7 218) (L 39517 25 732) (L 39553 89 63) (L 39554 163 273);
  Path (L 39514 7 90) (L 39515 25 604) (L 39551 88 31) (L 39552 162 145);
  Path (L 39512 6 1381) (L 39513 25 476) (L 39548 86 95) (L 39549 161 199);
  Path (L 39510 6 1253) (L 39511 25 348) (L 39546 85 63) (L 39547 160 148);
  Path (L 39508 6 1125) (L 39509 25 220) (L 39544 84 31) (L 39545 157 38);
  Path (L 39506 6 997) (L 39507 25 92) (L 39542 82 95) (L 39543 155 69);
  Path (L 39504 6 869) (L 39505 24 1093) (L 39540 81 63) (L 39541 133 103);
  Path (L 39502 6 741) (L 39503 24 965) (L 39538 80 31) (L 39539 130 834);
  Path (L 39500 6 613) (L 39501 24 837) (L 39536 78 95) (L 39537 129 411);
  Path (L 39498 6 485) (L 39499 24 709) (L 39534 77 63) (L 39535 123 958);
  Path (L 39496 6 357) (L 39497 24 581) (L 39532 76 31) (L 39533 121 262);
  Path (L 39494 6 229) (L 39495 24 453) (L 39530 74 95) (L 39531 118 265);
  Path (L 39492 6 101) (L 39493 24 325) (L 39528 73 63) (L 39529 114 447);
  Path (L 39489 5 1202) (L 39490 24 197) (L 39526 72 31) (L 39527 107 771);
  Path (L 39487 5 1074) (L 39488 24 69) (L 39524 70 95) (L 39525 103 1024);
  Path (L 39485 5 946) (L 39486 23 970) (L 39523 69 97) (L 39523 69 97)].
Local Lemma checked :
  ArbCheck.verified 56%nat lines56 /\
  ArbCheck.verified 57%nat lines57 /\
  ArbCheck.verified 58%nat lines58 /\
  ArbCheck.verified 59%nat lines59.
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
Lemma cert56 : exists r, nth_error PrfUpdate.rows 56 = Some r /\ wiring 56 r lines56.
Proof. exact (proj1 checked). Qed.
Lemma cert57 : exists r, nth_error PrfUpdate.rows 57 = Some r /\ wiring 57 r lines57.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert58 : exists r, nth_error PrfUpdate.rows 58 = Some r /\ wiring 58 r lines58.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert59 : exists r, nth_error PrfUpdate.rows 59 = Some r /\ wiring 59 r lines59.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows14.
