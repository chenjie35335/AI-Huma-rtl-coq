From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows24.
Definition lines96 := [
  Path (L 42309 7 511) (L 42310 25 1025) (L 42345 93 33) (L 42346 190 655);
  Path (L 42307 7 383) (L 42308 25 897) (L 42343 91 36) (L 42344 189 107);
  Path (L 42305 7 255) (L 42306 25 769) (L 42341 90 4) (L 42342 163 310);
  Path (L 42303 7 127) (L 42304 25 641) (L 42339 88 68) (L 42340 162 182);
  Path (L 42301 6 1418) (L 42302 25 513) (L 42337 87 36) (L 42338 161 236);
  Path (L 42299 6 1290) (L 42300 25 385) (L 42335 86 4) (L 42336 160 185);
  Path (L 42297 6 1162) (L 42298 25 257) (L 42333 84 68) (L 42334 157 75);
  Path (L 42295 6 1034) (L 42296 25 129) (L 42331 83 36) (L 42332 155 106);
  Path (L 42292 6 906) (L 42294 25 1) (L 42329 82 4) (L 42330 133 140);
  Path (L 42290 6 778) (L 42291 24 1002) (L 42327 80 68) (L 42328 130 871);
  Path (L 42288 6 650) (L 42289 24 874) (L 42325 79 36) (L 42326 129 448);
  Path (L 42286 6 522) (L 42287 24 746) (L 42323 78 4) (L 42324 123 995);
  Path (L 42284 6 394) (L 42285 24 618) (L 42320 76 68) (L 42322 121 299);
  Path (L 42282 6 266) (L 42283 24 490) (L 42318 75 36) (L 42319 118 302);
  Path (L 42280 6 138) (L 42281 24 362) (L 42316 74 4) (L 42317 114 484);
  Path (L 42278 6 10) (L 42279 24 234) (L 42314 72 68) (L 42315 107 808);
  Path (L 42276 5 1111) (L 42277 24 106) (L 42312 71 36) (L 42313 103 1061);
  Path (L 42274 5 983) (L 42275 23 1007) (L 42311 70 4) (L 42311 70 4)].
Definition lines97 := [
  Path (L 42384 7 512) (L 42385 25 1026) (L 42420 93 35) (L 42421 190 656);
  Path (L 42382 7 384) (L 42383 25 898) (L 42418 91 37) (L 42419 189 108);
  Path (L 42380 7 256) (L 42381 25 770) (L 42416 90 5) (L 42417 163 311);
  Path (L 42378 7 128) (L 42379 25 642) (L 42414 88 69) (L 42415 162 183);
  Path (L 42375 7 0) (L 42376 25 514) (L 42412 87 37) (L 42413 161 237);
  Path (L 42373 6 1291) (L 42374 25 386) (L 42410 86 5) (L 42411 160 186);
  Path (L 42371 6 1163) (L 42372 25 258) (L 42408 84 69) (L 42409 157 76);
  Path (L 42369 6 1035) (L 42370 25 130) (L 42406 83 37) (L 42407 155 107);
  Path (L 42367 6 907) (L 42368 25 2) (L 42403 82 5) (L 42404 133 141);
  Path (L 42365 6 779) (L 42366 24 1003) (L 42401 80 69) (L 42402 130 872);
  Path (L 42363 6 651) (L 42364 24 875) (L 42399 79 37) (L 42400 129 449);
  Path (L 42361 6 523) (L 42362 24 747) (L 42397 78 5) (L 42398 123 996);
  Path (L 42359 6 395) (L 42360 24 619) (L 42395 76 69) (L 42396 121 300);
  Path (L 42357 6 267) (L 42358 24 491) (L 42393 75 37) (L 42394 118 303);
  Path (L 42355 6 139) (L 42356 24 363) (L 42391 74 5) (L 42392 114 485);
  Path (L 42353 6 11) (L 42354 24 235) (L 42389 72 69) (L 42390 107 809);
  Path (L 42351 5 1112) (L 42352 24 107) (L 42387 71 37) (L 42388 103 1062);
  Path (L 42349 5 984) (L 42350 23 1008) (L 42386 70 5) (L 42386 70 5)].
Definition lines98 := [
  Path (L 42459 7 513) (L 42460 25 1027) (L 42496 93 37) (L 42497 190 657);
  Path (L 42457 7 385) (L 42458 25 899) (L 42494 91 38) (L 42495 189 109);
  Path (L 42455 7 257) (L 42456 25 771) (L 42492 90 6) (L 42493 163 312);
  Path (L 42453 7 129) (L 42454 25 643) (L 42489 88 70) (L 42491 162 184);
  Path (L 42451 7 1) (L 42452 25 515) (L 42487 87 38) (L 42488 161 238);
  Path (L 42449 6 1292) (L 42450 25 387) (L 42485 86 6) (L 42486 160 187);
  Path (L 42447 6 1164) (L 42448 25 259) (L 42483 84 70) (L 42484 157 77);
  Path (L 42445 6 1036) (L 42446 25 131) (L 42481 83 38) (L 42482 155 108);
  Path (L 42443 6 908) (L 42444 25 3) (L 42479 82 6) (L 42480 133 142);
  Path (L 42440 6 780) (L 42442 24 1004) (L 42477 80 70) (L 42478 130 873);
  Path (L 42438 6 652) (L 42439 24 876) (L 42475 79 38) (L 42476 129 450);
  Path (L 42436 6 524) (L 42437 24 748) (L 42473 78 6) (L 42474 123 997);
  Path (L 42434 6 396) (L 42435 24 620) (L 42471 76 70) (L 42472 121 301);
  Path (L 42432 6 268) (L 42433 24 492) (L 42469 75 38) (L 42470 118 304);
  Path (L 42429 6 140) (L 42431 24 364) (L 42467 74 6) (L 42468 114 486);
  Path (L 42427 6 12) (L 42428 24 236) (L 42465 72 70) (L 42466 107 810);
  Path (L 42425 5 1113) (L 42426 24 108) (L 42463 71 38) (L 42464 103 1063);
  Path (L 42423 5 985) (L 42424 23 1009) (L 42462 70 6) (L 42462 70 6)].
Definition lines99 := [
  Path (L 42534 7 514) (L 42535 25 1028) (L 42571 93 39) (L 42572 190 658);
  Path (L 42532 7 386) (L 42533 25 900) (L 42569 91 39) (L 42570 189 110);
  Path (L 42530 7 258) (L 42531 25 772) (L 42567 90 7) (L 42568 163 313);
  Path (L 42528 7 130) (L 42529 25 644) (L 42565 88 71) (L 42566 162 185);
  Path (L 42526 7 2) (L 42527 25 516) (L 42563 87 39) (L 42564 161 239);
  Path (L 42524 6 1293) (L 42525 25 388) (L 42561 86 7) (L 42562 160 188);
  Path (L 42522 6 1165) (L 42523 25 260) (L 42559 84 71) (L 42560 157 78);
  Path (L 42520 6 1037) (L 42521 25 132) (L 42557 83 39) (L 42558 155 109);
  Path (L 42518 6 909) (L 42519 25 4) (L 42555 82 7) (L 42556 133 143);
  Path (L 42516 6 781) (L 42517 24 1005) (L 42553 80 71) (L 42554 130 874);
  Path (L 42513 6 653) (L 42514 24 877) (L 42551 79 39) (L 42552 129 451);
  Path (L 42511 6 525) (L 42512 24 749) (L 42549 78 7) (L 42550 123 998);
  Path (L 42509 6 397) (L 42510 24 621) (L 42547 76 71) (L 42548 121 302);
  Path (L 42507 6 269) (L 42508 24 493) (L 42545 75 39) (L 42546 118 305);
  Path (L 42505 6 141) (L 42506 24 365) (L 42542 74 7) (L 42543 114 487);
  Path (L 42503 6 13) (L 42504 24 237) (L 42540 72 71) (L 42541 107 811);
  Path (L 42501 5 1114) (L 42502 24 109) (L 42538 71 39) (L 42539 103 1064);
  Path (L 42499 5 986) (L 42500 23 1010) (L 42537 70 7) (L 42537 70 7)].
Local Lemma checked :
  ArbCheck.verified 96%nat lines96 /\
  ArbCheck.verified 97%nat lines97 /\
  ArbCheck.verified 98%nat lines98 /\
  ArbCheck.verified 99%nat lines99.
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
Lemma cert96 : exists r, nth_error PrfUpdate.rows 96 = Some r /\ wiring 96 r lines96.
Proof. exact (proj1 checked). Qed.
Lemma cert97 : exists r, nth_error PrfUpdate.rows 97 = Some r /\ wiring 97 r lines97.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert98 : exists r, nth_error PrfUpdate.rows 98 = Some r /\ wiring 98 r lines98.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert99 : exists r, nth_error PrfUpdate.rows 99 = Some r /\ wiring 99 r lines99.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows24.
