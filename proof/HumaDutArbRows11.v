From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows11.
Definition lines44 := [
  Path (L 38381 7 459) (L 38382 25 973) (L 38418 92 52) (L 38419 190 603);
  Path (L 38379 7 331) (L 38380 25 845) (L 38415 90 80) (L 38417 189 55);
  Path (L 38377 7 203) (L 38378 25 717) (L 38413 89 48) (L 38414 163 258);
  Path (L 38375 7 75) (L 38376 25 589) (L 38411 88 16) (L 38412 162 130);
  Path (L 38373 6 1366) (L 38374 25 461) (L 38409 86 80) (L 38410 161 184);
  Path (L 38371 6 1238) (L 38372 25 333) (L 38407 85 48) (L 38408 160 133);
  Path (L 38369 6 1110) (L 38370 25 205) (L 38405 84 16) (L 38406 157 23);
  Path (L 38367 6 982) (L 38368 25 77) (L 38403 82 80) (L 38404 155 54);
  Path (L 38365 6 854) (L 38366 24 1078) (L 38401 81 48) (L 38402 133 88);
  Path (L 38363 6 726) (L 38364 24 950) (L 38399 80 16) (L 38400 130 819);
  Path (L 38361 6 598) (L 38362 24 822) (L 38397 78 80) (L 38398 129 396);
  Path (L 38359 6 470) (L 38360 24 694) (L 38395 77 48) (L 38396 123 943);
  Path (L 38356 6 342) (L 38358 24 566) (L 38393 76 16) (L 38394 121 247);
  Path (L 38354 6 214) (L 38355 24 438) (L 38391 74 80) (L 38392 118 250);
  Path (L 38352 6 86) (L 38353 24 310) (L 38389 73 48) (L 38390 114 432);
  Path (L 38350 5 1187) (L 38351 24 182) (L 38387 72 16) (L 38388 107 756);
  Path (L 38348 5 1059) (L 38349 24 54) (L 38384 70 80) (L 38386 103 1009);
  Path (L 38346 5 931) (L 38347 23 955) (L 38383 69 82) (L 38383 69 82)].
Definition lines45 := [
  Path (L 38457 7 460) (L 38458 25 974) (L 38494 92 54) (L 38495 190 604);
  Path (L 38455 7 332) (L 38456 25 846) (L 38492 90 81) (L 38493 189 56);
  Path (L 38453 7 204) (L 38454 25 718) (L 38489 89 49) (L 38490 163 259);
  Path (L 38450 7 76) (L 38451 25 590) (L 38487 88 17) (L 38488 162 131);
  Path (L 38448 6 1367) (L 38449 25 462) (L 38485 86 81) (L 38486 161 185);
  Path (L 38446 6 1239) (L 38447 25 334) (L 38483 85 49) (L 38484 160 134);
  Path (L 38444 6 1111) (L 38445 25 206) (L 38481 84 17) (L 38482 157 24);
  Path (L 38442 6 983) (L 38443 25 78) (L 38479 82 81) (L 38480 155 55);
  Path (L 38440 6 855) (L 38441 24 1079) (L 38477 81 49) (L 38478 133 89);
  Path (L 38438 6 727) (L 38439 24 951) (L 38475 80 17) (L 38476 130 820);
  Path (L 38436 6 599) (L 38437 24 823) (L 38473 78 81) (L 38474 129 397);
  Path (L 38434 6 471) (L 38435 24 695) (L 38471 77 49) (L 38472 123 944);
  Path (L 38432 6 343) (L 38433 24 567) (L 38468 76 17) (L 38469 121 248);
  Path (L 38429 6 215) (L 38430 24 439) (L 38466 74 81) (L 38467 118 251);
  Path (L 38427 6 87) (L 38428 24 311) (L 38464 73 49) (L 38465 114 433);
  Path (L 38425 5 1188) (L 38426 24 183) (L 38462 72 17) (L 38463 107 757);
  Path (L 38423 5 1060) (L 38424 24 55) (L 38460 70 81) (L 38461 103 1010);
  Path (L 38421 5 932) (L 38422 23 956) (L 38459 69 83) (L 38459 69 83)].
Definition lines46 := [
  Path (L 38534 7 461) (L 38535 25 975) (L 38571 92 56) (L 38572 190 605);
  Path (L 38532 7 333) (L 38533 25 847) (L 38569 90 82) (L 38570 189 57);
  Path (L 38530 7 205) (L 38531 25 719) (L 38566 89 50) (L 38568 163 260);
  Path (L 38526 7 77) (L 38529 25 591) (L 38564 88 18) (L 38565 162 132);
  Path (L 38524 6 1368) (L 38525 25 463) (L 38562 86 82) (L 38563 161 186);
  Path (L 38522 6 1240) (L 38523 25 335) (L 38560 85 50) (L 38561 160 135);
  Path (L 38520 6 1112) (L 38521 25 207) (L 38558 84 18) (L 38559 157 25);
  Path (L 38518 6 984) (L 38519 25 79) (L 38556 82 82) (L 38557 155 56);
  Path (L 38516 6 856) (L 38517 24 1080) (L 38554 81 50) (L 38555 133 90);
  Path (L 38514 6 728) (L 38515 24 952) (L 38552 80 18) (L 38553 130 821);
  Path (L 38512 6 600) (L 38513 24 824) (L 38550 78 82) (L 38551 129 398);
  Path (L 38510 6 472) (L 38511 24 696) (L 38548 77 50) (L 38549 123 945);
  Path (L 38508 6 344) (L 38509 24 568) (L 38545 76 18) (L 38547 121 249);
  Path (L 38505 6 216) (L 38507 24 440) (L 38543 74 82) (L 38544 118 252);
  Path (L 38503 6 88) (L 38504 24 312) (L 38541 73 50) (L 38542 114 434);
  Path (L 38501 5 1189) (L 38502 24 184) (L 38539 72 18) (L 38540 107 758);
  Path (L 38499 5 1061) (L 38500 24 56) (L 38537 70 82) (L 38538 103 1011);
  Path (L 38497 5 933) (L 38498 23 957) (L 38536 69 84) (L 38536 69 84)].
Definition lines47 := [
  Path (L 38610 7 462) (L 38611 25 976) (L 38648 92 58) (L 38649 190 606);
  Path (L 38608 7 334) (L 38609 25 848) (L 38646 90 83) (L 38647 189 58);
  Path (L 38606 7 206) (L 38607 25 720) (L 38644 89 51) (L 38645 163 261);
  Path (L 38604 7 78) (L 38605 25 592) (L 38641 88 19) (L 38642 162 133);
  Path (L 38601 6 1369) (L 38602 25 464) (L 38639 86 83) (L 38640 161 187);
  Path (L 38599 6 1241) (L 38600 25 336) (L 38637 85 51) (L 38638 160 136);
  Path (L 38597 6 1113) (L 38598 25 208) (L 38635 84 19) (L 38636 157 26);
  Path (L 38595 6 985) (L 38596 25 80) (L 38633 82 83) (L 38634 155 57);
  Path (L 38593 6 857) (L 38594 24 1081) (L 38631 81 51) (L 38632 133 91);
  Path (L 38591 6 729) (L 38592 24 953) (L 38629 80 19) (L 38630 130 822);
  Path (L 38589 6 601) (L 38590 24 825) (L 38627 78 83) (L 38628 129 399);
  Path (L 38587 6 473) (L 38588 24 697) (L 38625 77 51) (L 38626 123 946);
  Path (L 38585 6 345) (L 38586 24 569) (L 38623 76 19) (L 38624 121 250);
  Path (L 38583 6 217) (L 38584 24 441) (L 38619 74 83) (L 38620 118 253);
  Path (L 38580 6 89) (L 38581 24 313) (L 38617 73 51) (L 38618 114 435);
  Path (L 38578 5 1190) (L 38579 24 185) (L 38615 72 19) (L 38616 107 759);
  Path (L 38576 5 1062) (L 38577 24 57) (L 38613 70 83) (L 38614 103 1012);
  Path (L 38574 5 934) (L 38575 23 958) (L 38612 69 85) (L 38612 69 85)].
Local Lemma checked :
  ArbCheck.verified 44%nat lines44 /\
  ArbCheck.verified 45%nat lines45 /\
  ArbCheck.verified 46%nat lines46 /\
  ArbCheck.verified 47%nat lines47.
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
Lemma cert44 : exists r, nth_error PrfUpdate.rows 44 = Some r /\ wiring 44 r lines44.
Proof. exact (proj1 checked). Qed.
Lemma cert45 : exists r, nth_error PrfUpdate.rows 45 = Some r /\ wiring 45 r lines45.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert46 : exists r, nth_error PrfUpdate.rows 46 = Some r /\ wiring 46 r lines46.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert47 : exists r, nth_error PrfUpdate.rows 47 = Some r /\ wiring 47 r lines47.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows11.
