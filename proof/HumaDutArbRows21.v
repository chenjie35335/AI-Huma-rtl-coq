From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows21.
Definition lines84 := [
  Path (L 41405 7 499) (L 41406 25 1013) (L 41442 93 9) (L 41443 190 643);
  Path (L 41403 7 371) (L 41404 25 885) (L 41439 91 24) (L 41441 189 95);
  Path (L 41400 7 243) (L 41402 25 757) (L 41437 89 88) (L 41438 163 298);
  Path (L 41398 7 115) (L 41399 25 629) (L 41435 88 56) (L 41436 162 170);
  Path (L 41396 6 1406) (L 41397 25 501) (L 41433 87 24) (L 41434 161 224);
  Path (L 41394 6 1278) (L 41395 25 373) (L 41431 85 88) (L 41432 160 173);
  Path (L 41392 6 1150) (L 41393 25 245) (L 41429 84 56) (L 41430 157 63);
  Path (L 41390 6 1022) (L 41391 25 117) (L 41427 83 24) (L 41428 155 94);
  Path (L 41388 6 894) (L 41389 24 1118) (L 41425 81 88) (L 41426 133 128);
  Path (L 41386 6 766) (L 41387 24 990) (L 41423 80 56) (L 41424 130 859);
  Path (L 41384 6 638) (L 41385 24 862) (L 41421 79 24) (L 41422 129 436);
  Path (L 41382 6 510) (L 41383 24 734) (L 41418 77 88) (L 41420 123 983);
  Path (L 41379 6 382) (L 41381 24 606) (L 41416 76 56) (L 41417 121 287);
  Path (L 41377 6 254) (L 41378 24 478) (L 41414 75 24) (L 41415 118 290);
  Path (L 41375 6 126) (L 41376 24 350) (L 41412 73 88) (L 41413 114 472);
  Path (L 41373 5 1227) (L 41374 24 222) (L 41410 72 56) (L 41411 107 796);
  Path (L 41371 5 1099) (L 41372 24 94) (L 41408 71 24) (L 41409 103 1049);
  Path (L 41369 5 971) (L 41370 23 995) (L 41407 69 122) (L 41407 69 122)].
Definition lines85 := [
  Path (L 41481 7 500) (L 41482 25 1014) (L 41518 93 11) (L 41519 190 644);
  Path (L 41479 7 372) (L 41480 25 886) (L 41516 91 25) (L 41517 189 96);
  Path (L 41477 7 244) (L 41478 25 758) (L 41513 89 89) (L 41514 163 299);
  Path (L 41474 7 116) (L 41475 25 630) (L 41511 88 57) (L 41512 162 171);
  Path (L 41472 6 1407) (L 41473 25 502) (L 41509 87 25) (L 41510 161 225);
  Path (L 41470 6 1279) (L 41471 25 374) (L 41507 85 89) (L 41508 160 174);
  Path (L 41468 6 1151) (L 41469 25 246) (L 41505 84 57) (L 41506 157 64);
  Path (L 41466 6 1023) (L 41467 25 118) (L 41503 83 25) (L 41504 155 95);
  Path (L 41464 6 895) (L 41465 24 1119) (L 41501 81 89) (L 41502 133 129);
  Path (L 41462 6 767) (L 41463 24 991) (L 41499 80 57) (L 41500 130 860);
  Path (L 41460 6 639) (L 41461 24 863) (L 41497 79 25) (L 41498 129 437);
  Path (L 41458 6 511) (L 41459 24 735) (L 41495 77 89) (L 41496 123 984);
  Path (L 41456 6 383) (L 41457 24 607) (L 41492 76 57) (L 41493 121 288);
  Path (L 41453 6 255) (L 41454 24 479) (L 41490 75 25) (L 41491 118 291);
  Path (L 41451 6 127) (L 41452 24 351) (L 41488 73 89) (L 41489 114 473);
  Path (L 41449 5 1228) (L 41450 24 223) (L 41486 72 57) (L 41487 107 797);
  Path (L 41447 5 1100) (L 41448 24 95) (L 41484 71 25) (L 41485 103 1050);
  Path (L 41445 5 972) (L 41446 23 996) (L 41483 69 123) (L 41483 69 123)].
Definition lines86 := [
  Path (L 41557 7 501) (L 41558 25 1015) (L 41594 93 13) (L 41595 190 645);
  Path (L 41555 7 373) (L 41556 25 887) (L 41592 91 26) (L 41593 189 97);
  Path (L 41553 7 245) (L 41554 25 759) (L 41589 89 90) (L 41591 163 300);
  Path (L 41550 7 117) (L 41552 25 631) (L 41587 88 58) (L 41588 162 172);
  Path (L 41548 6 1408) (L 41549 25 503) (L 41585 87 26) (L 41586 161 226);
  Path (L 41546 6 1280) (L 41547 25 375) (L 41583 85 90) (L 41584 160 175);
  Path (L 41544 6 1152) (L 41545 25 247) (L 41581 84 58) (L 41582 157 65);
  Path (L 41542 6 1024) (L 41543 25 119) (L 41579 83 26) (L 41580 155 96);
  Path (L 41540 6 896) (L 41541 24 1120) (L 41577 81 90) (L 41578 133 130);
  Path (L 41538 6 768) (L 41539 24 992) (L 41575 80 58) (L 41576 130 861);
  Path (L 41536 6 640) (L 41537 24 864) (L 41573 79 26) (L 41574 129 438);
  Path (L 41534 6 512) (L 41535 24 736) (L 41571 77 90) (L 41572 123 985);
  Path (L 41532 6 384) (L 41533 24 608) (L 41568 76 58) (L 41570 121 289);
  Path (L 41529 6 256) (L 41531 24 480) (L 41566 75 26) (L 41567 118 292);
  Path (L 41527 6 128) (L 41528 24 352) (L 41564 73 90) (L 41565 114 474);
  Path (L 41525 6 0) (L 41526 24 224) (L 41562 72 58) (L 41563 107 798);
  Path (L 41523 5 1101) (L 41524 24 96) (L 41560 71 26) (L 41561 103 1051);
  Path (L 41521 5 973) (L 41522 23 997) (L 41559 69 124) (L 41559 69 124)].
Definition lines87 := [
  Path (L 41633 7 502) (L 41634 25 1016) (L 41669 93 15) (L 41670 190 646);
  Path (L 41631 7 374) (L 41632 25 888) (L 41667 91 27) (L 41668 189 98);
  Path (L 41629 7 246) (L 41630 25 760) (L 41665 89 91) (L 41666 163 301);
  Path (L 41627 7 118) (L 41628 25 632) (L 41663 88 59) (L 41664 162 173);
  Path (L 41624 6 1409) (L 41625 25 504) (L 41661 87 27) (L 41662 161 227);
  Path (L 41622 6 1281) (L 41623 25 376) (L 41659 85 91) (L 41660 160 176);
  Path (L 41620 6 1153) (L 41621 25 248) (L 41657 84 59) (L 41658 157 66);
  Path (L 41618 6 1025) (L 41619 25 120) (L 41655 83 27) (L 41656 155 97);
  Path (L 41616 6 897) (L 41617 24 1121) (L 41652 81 91) (L 41653 133 131);
  Path (L 41614 6 769) (L 41615 24 993) (L 41650 80 59) (L 41651 130 862);
  Path (L 41612 6 641) (L 41613 24 865) (L 41648 79 27) (L 41649 129 439);
  Path (L 41610 6 513) (L 41611 24 737) (L 41646 77 91) (L 41647 123 986);
  Path (L 41608 6 385) (L 41609 24 609) (L 41644 76 59) (L 41645 121 290);
  Path (L 41606 6 257) (L 41607 24 481) (L 41642 75 27) (L 41643 118 293);
  Path (L 41603 6 129) (L 41604 24 353) (L 41640 73 91) (L 41641 114 475);
  Path (L 41601 6 1) (L 41602 24 225) (L 41638 72 59) (L 41639 107 799);
  Path (L 41599 5 1102) (L 41600 24 97) (L 41636 71 27) (L 41637 103 1052);
  Path (L 41597 5 974) (L 41598 23 998) (L 41635 69 125) (L 41635 69 125)].
Local Lemma checked :
  ArbCheck.verified 84%nat lines84 /\
  ArbCheck.verified 85%nat lines85 /\
  ArbCheck.verified 86%nat lines86 /\
  ArbCheck.verified 87%nat lines87.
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
Lemma cert84 : exists r, nth_error PrfUpdate.rows 84 = Some r /\ wiring 84 r lines84.
Proof. exact (proj1 checked). Qed.
Lemma cert85 : exists r, nth_error PrfUpdate.rows 85 = Some r /\ wiring 85 r lines85.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert86 : exists r, nth_error PrfUpdate.rows 86 = Some r /\ wiring 86 r lines86.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert87 : exists r, nth_error PrfUpdate.rows 87 = Some r /\ wiring 87 r lines87.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows21.
