From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows04.
Definition lines16 := [
  Path (L 36274 7 431) (L 36275 25 945) (L 36312 91 100) (L 36313 190 575);
  Path (L 36272 7 303) (L 36273 25 817) (L 36310 90 52) (L 36311 189 27);
  Path (L 36270 7 175) (L 36271 25 689) (L 36308 89 20) (L 36309 163 230);
  Path (L 36268 7 47) (L 36269 25 561) (L 36306 87 84) (L 36307 162 102);
  Path (L 36266 6 1338) (L 36267 25 433) (L 36304 86 52) (L 36305 161 156);
  Path (L 36264 6 1210) (L 36265 25 305) (L 36302 85 20) (L 36303 160 105);
  Path (L 36262 6 1082) (L 36263 25 177) (L 36300 83 84) (L 36301 156 1032);
  Path (L 36260 6 954) (L 36261 25 49) (L 36296 82 52) (L 36299 155 26);
  Path (L 36257 6 826) (L 36259 24 1050) (L 36294 81 20) (L 36295 133 60);
  Path (L 36255 6 698) (L 36256 24 922) (L 36292 79 84) (L 36293 130 791);
  Path (L 36253 6 570) (L 36254 24 794) (L 36290 78 52) (L 36291 129 368);
  Path (L 36251 6 442) (L 36252 24 666) (L 36288 77 20) (L 36289 123 915);
  Path (L 36249 6 314) (L 36250 24 538) (L 36286 75 84) (L 36287 121 219);
  Path (L 36247 6 186) (L 36248 24 410) (L 36284 74 52) (L 36285 118 222);
  Path (L 36245 6 58) (L 36246 24 282) (L 36282 73 20) (L 36283 114 404);
  Path (L 36243 5 1159) (L 36244 24 154) (L 36280 71 84) (L 36281 107 728);
  Path (L 36241 5 1031) (L 36242 24 26) (L 36278 70 52) (L 36279 103 981);
  Path (L 36239 5 903) (L 36240 23 927) (L 36276 69 54) (L 36276 69 54)].
Definition lines17 := [
  Path (L 36351 7 432) (L 36352 25 946) (L 36388 91 102) (L 36389 190 576);
  Path (L 36349 7 304) (L 36350 25 818) (L 36386 90 53) (L 36387 189 28);
  Path (L 36347 7 176) (L 36348 25 690) (L 36384 89 21) (L 36385 163 231);
  Path (L 36345 7 48) (L 36346 25 562) (L 36382 87 85) (L 36383 162 103);
  Path (L 36343 6 1339) (L 36344 25 434) (L 36380 86 53) (L 36381 161 157);
  Path (L 36341 6 1211) (L 36342 25 306) (L 36378 85 21) (L 36379 160 106);
  Path (L 36339 6 1083) (L 36340 25 178) (L 36376 83 85) (L 36377 156 1033);
  Path (L 36337 6 955) (L 36338 25 50) (L 36374 82 53) (L 36375 155 27);
  Path (L 36335 6 827) (L 36336 24 1051) (L 36371 81 21) (L 36372 133 61);
  Path (L 36332 6 699) (L 36333 24 923) (L 36369 79 85) (L 36370 130 792);
  Path (L 36330 6 571) (L 36331 24 795) (L 36367 78 53) (L 36368 129 369);
  Path (L 36328 6 443) (L 36329 24 667) (L 36365 77 21) (L 36366 123 916);
  Path (L 36326 6 315) (L 36327 24 539) (L 36363 75 85) (L 36364 121 220);
  Path (L 36324 6 187) (L 36325 24 411) (L 36361 74 53) (L 36362 118 223);
  Path (L 36322 6 59) (L 36323 24 283) (L 36359 73 21) (L 36360 114 405);
  Path (L 36320 5 1160) (L 36321 24 155) (L 36357 71 85) (L 36358 107 729);
  Path (L 36318 5 1032) (L 36319 24 27) (L 36355 70 53) (L 36356 103 982);
  Path (L 36316 5 904) (L 36317 23 928) (L 36354 69 55) (L 36354 69 55)].
Definition lines18 := [
  Path (L 36428 7 433) (L 36429 25 947) (L 36465 92 0) (L 36466 190 577);
  Path (L 36426 7 305) (L 36427 25 819) (L 36463 90 54) (L 36464 189 29);
  Path (L 36424 7 177) (L 36425 25 691) (L 36461 89 22) (L 36462 163 232);
  Path (L 36422 7 49) (L 36423 25 563) (L 36459 87 86) (L 36460 162 104);
  Path (L 36420 6 1340) (L 36421 25 435) (L 36457 86 54) (L 36458 161 158);
  Path (L 36418 6 1212) (L 36419 25 307) (L 36455 85 22) (L 36456 160 107);
  Path (L 36416 6 1084) (L 36417 25 179) (L 36453 83 86) (L 36454 156 1034);
  Path (L 36414 6 956) (L 36415 25 51) (L 36451 82 54) (L 36452 155 28);
  Path (L 36412 6 828) (L 36413 24 1052) (L 36448 81 22) (L 36450 133 62);
  Path (L 36409 6 700) (L 36411 24 924) (L 36446 79 86) (L 36447 130 793);
  Path (L 36407 6 572) (L 36408 24 796) (L 36444 78 54) (L 36445 129 370);
  Path (L 36405 6 444) (L 36406 24 668) (L 36442 77 22) (L 36443 123 917);
  Path (L 36403 6 316) (L 36404 24 540) (L 36440 75 86) (L 36441 121 221);
  Path (L 36401 6 188) (L 36402 24 412) (L 36438 74 54) (L 36439 118 224);
  Path (L 36399 6 60) (L 36400 24 284) (L 36436 73 22) (L 36437 114 406);
  Path (L 36397 5 1161) (L 36398 24 156) (L 36434 71 86) (L 36435 107 730);
  Path (L 36395 5 1033) (L 36396 24 28) (L 36432 70 54) (L 36433 103 983);
  Path (L 36393 5 905) (L 36394 23 929) (L 36431 69 56) (L 36431 69 56)].
Definition lines19 := [
  Path (L 36504 7 434) (L 36505 25 948) (L 36541 92 2) (L 36542 190 578);
  Path (L 36502 7 306) (L 36503 25 820) (L 36539 90 55) (L 36540 189 30);
  Path (L 36500 7 178) (L 36501 25 692) (L 36537 89 23) (L 36538 163 233);
  Path (L 36498 7 50) (L 36499 25 564) (L 36535 87 87) (L 36536 162 105);
  Path (L 36496 6 1341) (L 36497 25 436) (L 36533 86 55) (L 36534 161 159);
  Path (L 36494 6 1213) (L 36495 25 308) (L 36531 85 23) (L 36532 160 108);
  Path (L 36492 6 1085) (L 36493 25 180) (L 36529 83 87) (L 36530 156 1035);
  Path (L 36490 6 957) (L 36491 25 52) (L 36527 82 55) (L 36528 155 29);
  Path (L 36488 6 829) (L 36489 24 1053) (L 36525 81 23) (L 36526 133 63);
  Path (L 36486 6 701) (L 36487 24 925) (L 36522 79 87) (L 36523 130 794);
  Path (L 36483 6 573) (L 36484 24 797) (L 36520 78 55) (L 36521 129 371);
  Path (L 36481 6 445) (L 36482 24 669) (L 36518 77 23) (L 36519 123 918);
  Path (L 36479 6 317) (L 36480 24 541) (L 36516 75 87) (L 36517 121 222);
  Path (L 36477 6 189) (L 36478 24 413) (L 36514 74 55) (L 36515 118 225);
  Path (L 36475 6 61) (L 36476 24 285) (L 36512 73 23) (L 36513 114 407);
  Path (L 36473 5 1162) (L 36474 24 157) (L 36510 71 87) (L 36511 107 731);
  Path (L 36471 5 1034) (L 36472 24 29) (L 36508 70 55) (L 36509 103 984);
  Path (L 36469 5 906) (L 36470 23 930) (L 36507 69 57) (L 36507 69 57)].
Local Lemma checked :
  ArbCheck.verified 16%nat lines16 /\
  ArbCheck.verified 17%nat lines17 /\
  ArbCheck.verified 18%nat lines18 /\
  ArbCheck.verified 19%nat lines19.
Proof.
  apply (ArbCheck.certify [
    false;false;false;false;false;true;true;true;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;true;true;true;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;true;true;true;false;true;true;true;false;true;true;true;
    false;true;true;true;false;true;true;true;false;true;true;true;true;false;false;false;
    false;false;false;false;false;false;false;true;false;false;false;true;false;false;false;false;
    false;false;true;false;false;false;true;false;false;true;false;true;false;false;false;false;
    false;true;true;false;false;true;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;true;true;false;false;false;
    true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;true;true]).
  vm_compute. reflexivity.
Qed.
Lemma cert16 : exists r, nth_error PrfUpdate.rows 16 = Some r /\ wiring 16 r lines16.
Proof. exact (proj1 checked). Qed.
Lemma cert17 : exists r, nth_error PrfUpdate.rows 17 = Some r /\ wiring 17 r lines17.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert18 : exists r, nth_error PrfUpdate.rows 18 = Some r /\ wiring 18 r lines18.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert19 : exists r, nth_error PrfUpdate.rows 19 = Some r /\ wiring 19 r lines19.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows04.
