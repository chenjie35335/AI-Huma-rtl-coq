From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows08.
Definition lines32 := [
  Path (L 37482 7 447) (L 37483 25 961) (L 37519 92 28) (L 37520 190 591);
  Path (L 37480 7 319) (L 37481 25 833) (L 37517 90 68) (L 37518 189 43);
  Path (L 37478 7 191) (L 37479 25 705) (L 37515 89 36) (L 37516 163 246);
  Path (L 37476 7 63) (L 37477 25 577) (L 37513 88 4) (L 37514 162 118);
  Path (L 37474 6 1354) (L 37475 25 449) (L 37511 86 68) (L 37512 161 172);
  Path (L 37472 6 1226) (L 37473 25 321) (L 37508 85 36) (L 37510 160 121);
  Path (L 37469 6 1098) (L 37471 25 193) (L 37506 84 4) (L 37507 157 11);
  Path (L 37467 6 970) (L 37468 25 65) (L 37504 82 68) (L 37505 155 42);
  Path (L 37465 6 842) (L 37466 24 1066) (L 37502 81 36) (L 37503 133 76);
  Path (L 37463 6 714) (L 37464 24 938) (L 37500 80 4) (L 37501 130 807);
  Path (L 37461 6 586) (L 37462 24 810) (L 37497 78 68) (L 37499 129 384);
  Path (L 37459 6 458) (L 37460 24 682) (L 37495 77 36) (L 37496 123 931);
  Path (L 37457 6 330) (L 37458 24 554) (L 37493 76 4) (L 37494 121 235);
  Path (L 37455 6 202) (L 37456 24 426) (L 37491 74 68) (L 37492 118 238);
  Path (L 37453 6 74) (L 37454 24 298) (L 37489 73 36) (L 37490 114 420);
  Path (L 37451 5 1175) (L 37452 24 170) (L 37487 72 4) (L 37488 107 744);
  Path (L 37449 5 1047) (L 37450 24 42) (L 37485 70 68) (L 37486 103 997);
  Path (L 37447 5 919) (L 37448 23 943) (L 37484 69 70) (L 37484 69 70)].
Definition lines33 := [
  Path (L 37558 7 448) (L 37559 25 962) (L 37594 92 30) (L 37595 190 592);
  Path (L 37556 7 320) (L 37557 25 834) (L 37592 90 69) (L 37593 189 44);
  Path (L 37553 7 192) (L 37554 25 706) (L 37590 89 37) (L 37591 163 247);
  Path (L 37551 7 64) (L 37552 25 578) (L 37588 88 5) (L 37589 162 119);
  Path (L 37549 6 1355) (L 37550 25 450) (L 37586 86 69) (L 37587 161 173);
  Path (L 37547 6 1227) (L 37548 25 322) (L 37584 85 37) (L 37585 160 122);
  Path (L 37545 6 1099) (L 37546 25 194) (L 37581 84 5) (L 37582 157 12);
  Path (L 37543 6 971) (L 37544 25 66) (L 37579 82 69) (L 37580 155 43);
  Path (L 37541 6 843) (L 37542 24 1067) (L 37577 81 37) (L 37578 133 77);
  Path (L 37539 6 715) (L 37540 24 939) (L 37575 80 5) (L 37576 130 808);
  Path (L 37537 6 587) (L 37538 24 811) (L 37573 78 69) (L 37574 129 385);
  Path (L 37535 6 459) (L 37536 24 683) (L 37571 77 37) (L 37572 123 932);
  Path (L 37533 6 331) (L 37534 24 555) (L 37569 76 5) (L 37570 121 236);
  Path (L 37531 6 203) (L 37532 24 427) (L 37567 74 69) (L 37568 118 239);
  Path (L 37529 6 75) (L 37530 24 299) (L 37565 73 37) (L 37566 114 421);
  Path (L 37527 5 1176) (L 37528 24 171) (L 37563 72 5) (L 37564 107 745);
  Path (L 37525 5 1048) (L 37526 24 43) (L 37561 70 69) (L 37562 103 998);
  Path (L 37522 5 920) (L 37523 23 944) (L 37560 69 71) (L 37560 69 71)].
Definition lines34 := [
  Path (L 37632 7 449) (L 37633 25 963) (L 37669 92 32) (L 37670 190 593);
  Path (L 37630 7 321) (L 37631 25 835) (L 37666 90 70) (L 37668 189 45);
  Path (L 37628 7 193) (L 37629 25 707) (L 37664 89 38) (L 37665 163 248);
  Path (L 37626 7 65) (L 37627 25 579) (L 37662 88 6) (L 37663 162 120);
  Path (L 37624 6 1356) (L 37625 25 451) (L 37660 86 70) (L 37661 161 174);
  Path (L 37622 6 1228) (L 37623 25 323) (L 37658 85 38) (L 37659 160 123);
  Path (L 37620 6 1100) (L 37621 25 195) (L 37656 84 6) (L 37657 157 13);
  Path (L 37618 6 972) (L 37619 25 67) (L 37654 82 70) (L 37655 155 44);
  Path (L 37616 6 844) (L 37617 24 1068) (L 37652 81 38) (L 37653 133 78);
  Path (L 37614 6 716) (L 37615 24 940) (L 37650 80 6) (L 37651 130 809);
  Path (L 37612 6 588) (L 37613 24 812) (L 37648 78 70) (L 37649 129 386);
  Path (L 37610 6 460) (L 37611 24 684) (L 37646 77 38) (L 37647 123 933);
  Path (L 37607 6 332) (L 37609 24 556) (L 37644 76 6) (L 37645 121 237);
  Path (L 37605 6 204) (L 37606 24 428) (L 37642 74 70) (L 37643 118 240);
  Path (L 37603 6 76) (L 37604 24 300) (L 37640 73 38) (L 37641 114 422);
  Path (L 37601 5 1177) (L 37602 24 172) (L 37638 72 6) (L 37639 107 746);
  Path (L 37599 5 1049) (L 37600 24 44) (L 37635 70 70) (L 37637 103 999);
  Path (L 37597 5 921) (L 37598 23 945) (L 37634 69 72) (L 37634 69 72)].
Definition lines35 := [
  Path (L 37707 7 450) (L 37708 25 964) (L 37743 92 34) (L 37744 190 594);
  Path (L 37705 7 322) (L 37706 25 836) (L 37741 90 71) (L 37742 189 46);
  Path (L 37703 7 194) (L 37704 25 708) (L 37739 89 39) (L 37740 163 249);
  Path (L 37701 7 66) (L 37702 25 580) (L 37737 88 7) (L 37738 162 121);
  Path (L 37699 6 1357) (L 37700 25 452) (L 37735 86 71) (L 37736 161 175);
  Path (L 37697 6 1229) (L 37698 25 324) (L 37733 85 39) (L 37734 160 124);
  Path (L 37695 6 1101) (L 37696 25 196) (L 37731 84 7) (L 37732 157 14);
  Path (L 37693 6 973) (L 37694 25 68) (L 37729 82 71) (L 37730 155 45);
  Path (L 37690 6 845) (L 37691 24 1069) (L 37727 81 39) (L 37728 133 79);
  Path (L 37688 6 717) (L 37689 24 941) (L 37725 80 7) (L 37726 130 810);
  Path (L 37686 6 589) (L 37687 24 813) (L 37723 78 71) (L 37724 129 387);
  Path (L 37684 6 461) (L 37685 24 685) (L 37721 77 39) (L 37722 123 934);
  Path (L 37682 6 333) (L 37683 24 557) (L 37718 76 7) (L 37719 121 238);
  Path (L 37680 6 205) (L 37681 24 429) (L 37716 74 71) (L 37717 118 241);
  Path (L 37678 6 77) (L 37679 24 301) (L 37714 73 39) (L 37715 114 423);
  Path (L 37676 5 1178) (L 37677 24 173) (L 37712 72 7) (L 37713 107 747);
  Path (L 37674 5 1050) (L 37675 24 45) (L 37710 70 71) (L 37711 103 1000);
  Path (L 37672 5 922) (L 37673 23 946) (L 37709 69 73) (L 37709 69 73)].
Local Lemma checked :
  ArbCheck.verified 32%nat lines32 /\
  ArbCheck.verified 33%nat lines33 /\
  ArbCheck.verified 34%nat lines34 /\
  ArbCheck.verified 35%nat lines35.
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
Lemma cert32 : exists r, nth_error PrfUpdate.rows 32 = Some r /\ wiring 32 r lines32.
Proof. exact (proj1 checked). Qed.
Lemma cert33 : exists r, nth_error PrfUpdate.rows 33 = Some r /\ wiring 33 r lines33.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert34 : exists r, nth_error PrfUpdate.rows 34 = Some r /\ wiring 34 r lines34.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert35 : exists r, nth_error PrfUpdate.rows 35 = Some r /\ wiring 35 r lines35.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows08.
