From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows31.
Definition lines124 := [
  Path (L 44423 7 539) (L 44424 25 1053) (L 44459 93 89) (L 44460 190 683);
  Path (L 44421 7 411) (L 44422 25 925) (L 44457 91 64) (L 44458 189 135);
  Path (L 44419 7 283) (L 44420 25 797) (L 44455 90 32) (L 44456 163 338);
  Path (L 44417 7 155) (L 44418 25 669) (L 44453 89 0) (L 44454 162 210);
  Path (L 44415 7 27) (L 44416 25 541) (L 44451 87 64) (L 44452 161 264);
  Path (L 44413 6 1318) (L 44414 25 413) (L 44449 86 32) (L 44450 160 213);
  Path (L 44411 6 1190) (L 44412 25 285) (L 44447 85 0) (L 44448 157 103);
  Path (L 44408 6 1062) (L 44410 25 157) (L 44445 83 64) (L 44446 155 134);
  Path (L 44406 6 934) (L 44407 25 29) (L 44443 82 32) (L 44444 133 168);
  Path (L 44404 6 806) (L 44405 24 1030) (L 44441 81 0) (L 44442 130 899);
  Path (L 44402 6 678) (L 44403 24 902) (L 44439 79 64) (L 44440 129 476);
  Path (L 44400 6 550) (L 44401 24 774) (L 44436 78 32) (L 44438 123 1023);
  Path (L 44398 6 422) (L 44399 24 646) (L 44434 77 0) (L 44435 121 327);
  Path (L 44396 6 294) (L 44397 24 518) (L 44432 75 64) (L 44433 118 330);
  Path (L 44394 6 166) (L 44395 24 390) (L 44430 74 32) (L 44431 114 512);
  Path (L 44392 6 38) (L 44393 24 262) (L 44428 73 0) (L 44429 107 836);
  Path (L 44390 5 1139) (L 44391 24 134) (L 44426 71 64) (L 44427 103 1089);
  Path (L 44388 5 1011) (L 44389 24 6) (L 44425 70 32) (L 44425 70 32)].
Definition lines125 := [
  Path (L 44498 7 540) (L 44499 25 1054) (L 44534 93 91) (L 44535 190 684);
  Path (L 44496 7 412) (L 44497 25 926) (L 44532 91 65) (L 44533 189 136);
  Path (L 44494 7 284) (L 44495 25 798) (L 44530 90 33) (L 44531 163 339);
  Path (L 44491 7 156) (L 44492 25 670) (L 44528 89 1) (L 44529 162 211);
  Path (L 44489 7 28) (L 44490 25 542) (L 44526 87 65) (L 44527 161 265);
  Path (L 44487 6 1319) (L 44488 25 414) (L 44524 86 33) (L 44525 160 214);
  Path (L 44485 6 1191) (L 44486 25 286) (L 44522 85 1) (L 44523 157 104);
  Path (L 44483 6 1063) (L 44484 25 158) (L 44519 83 65) (L 44520 155 135);
  Path (L 44481 6 935) (L 44482 25 30) (L 44517 82 33) (L 44518 133 169);
  Path (L 44479 6 807) (L 44480 24 1031) (L 44515 81 1) (L 44516 130 900);
  Path (L 44477 6 679) (L 44478 24 903) (L 44513 79 65) (L 44514 129 477);
  Path (L 44475 6 551) (L 44476 24 775) (L 44511 78 33) (L 44512 123 1024);
  Path (L 44473 6 423) (L 44474 24 647) (L 44509 77 1) (L 44510 121 328);
  Path (L 44471 6 295) (L 44472 24 519) (L 44507 75 65) (L 44508 118 331);
  Path (L 44469 6 167) (L 44470 24 391) (L 44505 74 33) (L 44506 114 513);
  Path (L 44467 6 39) (L 44468 24 263) (L 44503 73 1) (L 44504 107 837);
  Path (L 44465 5 1140) (L 44466 24 135) (L 44501 71 65) (L 44502 103 1090);
  Path (L 44463 5 1012) (L 44464 24 7) (L 44500 70 33) (L 44500 70 33)].
Definition lines126 := [
  Path (L 44572 7 541) (L 44573 25 1055) (L 44609 93 93) (L 44610 190 685);
  Path (L 44570 7 413) (L 44571 25 927) (L 44607 91 66) (L 44608 189 137);
  Path (L 44568 7 285) (L 44569 25 799) (L 44604 90 34) (L 44606 163 340);
  Path (L 44566 7 157) (L 44567 25 671) (L 44602 89 2) (L 44603 162 212);
  Path (L 44564 7 29) (L 44565 25 543) (L 44600 87 66) (L 44601 161 266);
  Path (L 44562 6 1320) (L 44563 25 415) (L 44598 86 34) (L 44599 160 215);
  Path (L 44560 6 1192) (L 44561 25 287) (L 44596 85 2) (L 44597 157 105);
  Path (L 44558 6 1064) (L 44559 25 159) (L 44594 83 66) (L 44595 155 136);
  Path (L 44556 6 936) (L 44557 25 31) (L 44592 82 34) (L 44593 133 170);
  Path (L 44554 6 808) (L 44555 24 1032) (L 44590 81 2) (L 44591 130 901);
  Path (L 44552 6 680) (L 44553 24 904) (L 44588 79 66) (L 44589 129 478);
  Path (L 44550 6 552) (L 44551 24 776) (L 44586 78 34) (L 44587 123 1025);
  Path (L 44548 6 424) (L 44549 24 648) (L 44584 77 2) (L 44585 121 329);
  Path (L 44545 6 296) (L 44547 24 520) (L 44582 75 66) (L 44583 118 332);
  Path (L 44543 6 168) (L 44544 24 392) (L 44580 74 34) (L 44581 114 514);
  Path (L 44541 6 40) (L 44542 24 264) (L 44578 73 2) (L 44579 107 838);
  Path (L 44539 5 1141) (L 44540 24 136) (L 44576 71 66) (L 44577 103 1091);
  Path (L 44537 5 1013) (L 44538 24 8) (L 44574 70 34) (L 44574 70 34)].
Definition lines127 := [
  Path (L 44647 7 542) (L 44648 25 1056) (L 44684 93 95) (L 44685 190 686);
  Path (L 44645 7 414) (L 44646 25 928) (L 44682 91 67) (L 44683 189 138);
  Path (L 44643 7 286) (L 44644 25 800) (L 44680 90 35) (L 44681 163 341);
  Path (L 44641 7 158) (L 44642 25 672) (L 44677 89 3) (L 44678 162 213);
  Path (L 44639 7 30) (L 44640 25 544) (L 44675 87 67) (L 44676 161 267);
  Path (L 44637 6 1321) (L 44638 25 416) (L 44673 86 35) (L 44674 160 216);
  Path (L 44635 6 1193) (L 44636 25 288) (L 44671 85 3) (L 44672 157 106);
  Path (L 44633 6 1065) (L 44634 25 160) (L 44669 83 67) (L 44670 155 137);
  Path (L 44631 6 937) (L 44632 25 32) (L 44667 82 35) (L 44668 133 171);
  Path (L 44628 6 809) (L 44629 24 1033) (L 44665 81 3) (L 44666 130 902);
  Path (L 44626 6 681) (L 44627 24 905) (L 44663 79 67) (L 44664 129 479);
  Path (L 44624 6 553) (L 44625 24 777) (L 44661 78 35) (L 44662 123 1026);
  Path (L 44622 6 425) (L 44623 24 649) (L 44659 77 3) (L 44660 121 330);
  Path (L 44620 6 297) (L 44621 24 521) (L 44656 75 67) (L 44657 118 333);
  Path (L 44618 6 169) (L 44619 24 393) (L 44654 74 35) (L 44655 114 515);
  Path (L 44616 6 41) (L 44617 24 265) (L 44652 73 3) (L 44653 107 839);
  Path (L 44614 5 1142) (L 44615 24 137) (L 44650 71 67) (L 44651 103 1092);
  Path (L 44612 5 1014) (L 44613 24 9) (L 44649 70 35) (L 44649 70 35)].
Local Lemma checked :
  ArbCheck.verified 124%nat lines124 /\
  ArbCheck.verified 125%nat lines125 /\
  ArbCheck.verified 126%nat lines126 /\
  ArbCheck.verified 127%nat lines127.
Proof.
  apply (ArbCheck.certify [
    false;false;false;false;false;true;true;true;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;true;true;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;true;true;false;true;true;true;false;true;true;true;
    false;true;true;true;false;true;true;true;false;true;true;true;false;true;false;false;
    false;false;false;false;false;false;false;true;false;false;false;true;false;false;false;false;
    false;false;true;false;false;false;true;false;false;true;false;true;false;false;false;false;
    false;true;true;false;false;true;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;true;false;true;false;false;
    true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;true;true]).
  vm_compute. reflexivity.
Qed.
Lemma cert124 : exists r, nth_error PrfUpdate.rows 124 = Some r /\ wiring 124 r lines124.
Proof. exact (proj1 checked). Qed.
Lemma cert125 : exists r, nth_error PrfUpdate.rows 125 = Some r /\ wiring 125 r lines125.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert126 : exists r, nth_error PrfUpdate.rows 126 = Some r /\ wiring 126 r lines126.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert127 : exists r, nth_error PrfUpdate.rows 127 = Some r /\ wiring 127 r lines127.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows31.
