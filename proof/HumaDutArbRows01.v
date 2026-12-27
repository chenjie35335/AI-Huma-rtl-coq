From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows01.
Definition lines4 := [
  Path (L 35366 7 419) (L 35367 25 933) (L 35403 91 76) (L 35404 190 563);
  Path (L 35364 7 291) (L 35365 25 805) (L 35400 90 40) (L 35402 189 15);
  Path (L 35362 7 163) (L 35363 25 677) (L 35398 89 8) (L 35399 163 218);
  Path (L 35360 7 35) (L 35361 25 549) (L 35396 87 72) (L 35397 162 90);
  Path (L 35358 6 1326) (L 35359 25 421) (L 35394 86 40) (L 35395 161 144);
  Path (L 35356 6 1198) (L 35357 25 293) (L 35392 85 8) (L 35393 160 93);
  Path (L 35354 6 1070) (L 35355 25 165) (L 35390 83 72) (L 35391 156 1020);
  Path (L 35352 6 942) (L 35353 25 37) (L 35388 82 40) (L 35389 155 14);
  Path (L 35350 6 814) (L 35351 24 1038) (L 35386 81 8) (L 35387 133 48);
  Path (L 35348 6 686) (L 35349 24 910) (L 35384 79 72) (L 35385 130 779);
  Path (L 35346 6 558) (L 35347 24 782) (L 35382 78 40) (L 35383 129 356);
  Path (L 35344 6 430) (L 35345 24 654) (L 35380 77 8) (L 35381 123 903);
  Path (L 35341 6 302) (L 35343 24 526) (L 35378 75 72) (L 35379 121 207);
  Path (L 35339 6 174) (L 35340 24 398) (L 35376 74 40) (L 35377 118 210);
  Path (L 35337 6 46) (L 35338 24 270) (L 35374 73 8) (L 35375 114 392);
  Path (L 35335 5 1147) (L 35336 24 142) (L 35372 71 72) (L 35373 107 716);
  Path (L 35333 5 1019) (L 35334 24 14) (L 35369 70 40) (L 35371 103 969);
  Path (L 35331 5 891) (L 35332 23 915) (L 35368 69 42) (L 35368 69 42)].
Definition lines5 := [
  Path (L 35441 7 420) (L 35442 25 934) (L 35478 91 78) (L 35479 190 564);
  Path (L 35439 7 292) (L 35440 25 806) (L 35476 90 41) (L 35477 189 16);
  Path (L 35437 7 164) (L 35438 25 678) (L 35474 89 9) (L 35475 163 219);
  Path (L 35435 7 36) (L 35436 25 550) (L 35472 87 73) (L 35473 162 91);
  Path (L 35433 6 1327) (L 35434 25 422) (L 35470 86 41) (L 35471 161 145);
  Path (L 35431 6 1199) (L 35432 25 294) (L 35468 85 9) (L 35469 160 94);
  Path (L 35429 6 1071) (L 35430 25 166) (L 35466 83 73) (L 35467 156 1021);
  Path (L 35427 6 943) (L 35428 25 38) (L 35464 82 41) (L 35465 155 15);
  Path (L 35424 6 815) (L 35425 24 1039) (L 35462 81 9) (L 35463 133 49);
  Path (L 35422 6 687) (L 35423 24 911) (L 35460 79 73) (L 35461 130 780);
  Path (L 35420 6 559) (L 35421 24 783) (L 35458 78 41) (L 35459 129 357);
  Path (L 35418 6 431) (L 35419 24 655) (L 35456 77 9) (L 35457 123 904);
  Path (L 35416 6 303) (L 35417 24 527) (L 35452 75 73) (L 35453 121 208);
  Path (L 35414 6 175) (L 35415 24 399) (L 35450 74 41) (L 35451 118 211);
  Path (L 35412 6 47) (L 35413 24 271) (L 35448 73 9) (L 35449 114 393);
  Path (L 35410 5 1148) (L 35411 24 143) (L 35446 71 73) (L 35447 107 717);
  Path (L 35408 5 1020) (L 35409 24 15) (L 35444 70 41) (L 35445 103 970);
  Path (L 35406 5 892) (L 35407 23 916) (L 35443 69 43) (L 35443 69 43)].
Definition lines6 := [
  Path (L 35517 7 421) (L 35518 25 935) (L 35554 91 80) (L 35555 190 565);
  Path (L 35515 7 293) (L 35516 25 807) (L 35552 90 42) (L 35553 189 17);
  Path (L 35513 7 165) (L 35514 25 679) (L 35549 89 10) (L 35551 163 220);
  Path (L 35510 7 37) (L 35512 25 551) (L 35547 87 74) (L 35548 162 92);
  Path (L 35508 6 1328) (L 35509 25 423) (L 35545 86 42) (L 35546 161 146);
  Path (L 35506 6 1200) (L 35507 25 295) (L 35543 85 10) (L 35544 160 95);
  Path (L 35504 6 1072) (L 35505 25 167) (L 35541 83 74) (L 35542 156 1022);
  Path (L 35502 6 944) (L 35503 25 39) (L 35538 82 42) (L 35540 155 16);
  Path (L 35500 6 816) (L 35501 24 1040) (L 35536 81 10) (L 35537 133 50);
  Path (L 35498 6 688) (L 35499 24 912) (L 35534 79 74) (L 35535 130 781);
  Path (L 35496 6 560) (L 35497 24 784) (L 35532 78 42) (L 35533 129 358);
  Path (L 35494 6 432) (L 35495 24 656) (L 35530 77 10) (L 35531 123 905);
  Path (L 35492 6 304) (L 35493 24 528) (L 35528 75 74) (L 35529 121 209);
  Path (L 35490 6 176) (L 35491 24 400) (L 35526 74 42) (L 35527 118 212);
  Path (L 35488 6 48) (L 35489 24 272) (L 35524 73 10) (L 35525 114 394);
  Path (L 35486 5 1149) (L 35487 24 144) (L 35522 71 74) (L 35523 107 718);
  Path (L 35484 5 1021) (L 35485 24 16) (L 35520 70 42) (L 35521 103 971);
  Path (L 35482 5 893) (L 35483 23 917) (L 35519 69 44) (L 35519 69 44)].
Definition lines7 := [
  Path (L 35592 7 422) (L 35593 25 936) (L 35629 91 82) (L 35630 190 566);
  Path (L 35590 7 294) (L 35591 25 808) (L 35627 90 43) (L 35628 189 18);
  Path (L 35588 7 166) (L 35589 25 680) (L 35625 89 11) (L 35626 163 221);
  Path (L 35586 7 38) (L 35587 25 552) (L 35622 87 75) (L 35623 162 93);
  Path (L 35584 6 1329) (L 35585 25 424) (L 35620 86 43) (L 35621 161 147);
  Path (L 35582 6 1201) (L 35583 25 296) (L 35618 85 11) (L 35619 160 96);
  Path (L 35580 6 1073) (L 35581 25 168) (L 35616 83 75) (L 35617 156 1023);
  Path (L 35578 6 945) (L 35579 25 40) (L 35614 82 43) (L 35615 155 17);
  Path (L 35576 6 817) (L 35577 24 1041) (L 35612 81 11) (L 35613 133 51);
  Path (L 35574 6 689) (L 35575 24 913) (L 35610 79 75) (L 35611 130 782);
  Path (L 35572 6 561) (L 35573 24 785) (L 35608 78 43) (L 35609 129 359);
  Path (L 35570 6 433) (L 35571 24 657) (L 35606 77 11) (L 35607 123 906);
  Path (L 35568 6 305) (L 35569 24 529) (L 35604 75 75) (L 35605 121 210);
  Path (L 35566 6 177) (L 35567 24 401) (L 35602 74 43) (L 35603 118 213);
  Path (L 35563 6 49) (L 35564 24 273) (L 35600 73 11) (L 35601 114 395);
  Path (L 35561 5 1150) (L 35562 24 145) (L 35598 71 75) (L 35599 107 719);
  Path (L 35559 5 1022) (L 35560 24 17) (L 35596 70 43) (L 35597 103 972);
  Path (L 35557 5 894) (L 35558 23 918) (L 35595 69 45) (L 35595 69 45)].
Local Lemma checked :
  ArbCheck.verified 4%nat lines4 /\
  ArbCheck.verified 5%nat lines5 /\
  ArbCheck.verified 6%nat lines6 /\
  ArbCheck.verified 7%nat lines7.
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
Lemma cert4 : exists r, nth_error PrfUpdate.rows 4 = Some r /\ wiring 4 r lines4.
Proof. exact (proj1 checked). Qed.
Lemma cert5 : exists r, nth_error PrfUpdate.rows 5 = Some r /\ wiring 5 r lines5.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert6 : exists r, nth_error PrfUpdate.rows 6 = Some r /\ wiring 6 r lines6.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert7 : exists r, nth_error PrfUpdate.rows 7 = Some r /\ wiring 7 r lines7.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows01.
