From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows18.
Definition lines72 := [
  Path (L 40497 7 487) (L 40498 25 1001) (L 40533 92 108) (L 40534 190 631);
  Path (L 40494 7 359) (L 40496 25 873) (L 40531 91 12) (L 40532 189 83);
  Path (L 40492 7 231) (L 40493 25 745) (L 40529 89 76) (L 40530 163 286);
  Path (L 40490 7 103) (L 40491 25 617) (L 40527 88 44) (L 40528 162 158);
  Path (L 40488 6 1394) (L 40489 25 489) (L 40525 87 12) (L 40526 161 212);
  Path (L 40486 6 1266) (L 40487 25 361) (L 40522 85 76) (L 40524 160 161);
  Path (L 40483 6 1138) (L 40485 25 233) (L 40520 84 44) (L 40521 157 51);
  Path (L 40481 6 1010) (L 40482 25 105) (L 40518 83 12) (L 40519 155 82);
  Path (L 40479 6 882) (L 40480 24 1106) (L 40516 81 76) (L 40517 133 116);
  Path (L 40477 6 754) (L 40478 24 978) (L 40514 80 44) (L 40515 130 847);
  Path (L 40475 6 626) (L 40476 24 850) (L 40512 79 12) (L 40513 129 424);
  Path (L 40473 6 498) (L 40474 24 722) (L 40510 77 76) (L 40511 123 971);
  Path (L 40471 6 370) (L 40472 24 594) (L 40508 76 44) (L 40509 121 275);
  Path (L 40469 6 242) (L 40470 24 466) (L 40506 75 12) (L 40507 118 278);
  Path (L 40467 6 114) (L 40468 24 338) (L 40504 73 76) (L 40505 114 460);
  Path (L 40465 5 1215) (L 40466 24 210) (L 40502 72 44) (L 40503 107 784);
  Path (L 40462 5 1087) (L 40464 24 82) (L 40500 71 12) (L 40501 103 1037);
  Path (L 40460 5 959) (L 40461 23 983) (L 40499 69 110) (L 40499 69 110)].
Definition lines73 := [
  Path (L 40571 7 488) (L 40572 25 1002) (L 40609 92 110) (L 40610 190 632);
  Path (L 40569 7 360) (L 40570 25 874) (L 40606 91 13) (L 40607 189 84);
  Path (L 40567 7 232) (L 40568 25 746) (L 40604 89 77) (L 40605 163 287);
  Path (L 40565 7 104) (L 40566 25 618) (L 40602 88 45) (L 40603 162 159);
  Path (L 40563 6 1395) (L 40564 25 490) (L 40600 87 13) (L 40601 161 213);
  Path (L 40561 6 1267) (L 40562 25 362) (L 40598 85 77) (L 40599 160 162);
  Path (L 40559 6 1139) (L 40560 25 234) (L 40596 84 45) (L 40597 157 52);
  Path (L 40557 6 1011) (L 40558 25 106) (L 40594 83 13) (L 40595 155 83);
  Path (L 40555 6 883) (L 40556 24 1107) (L 40592 81 77) (L 40593 133 117);
  Path (L 40553 6 755) (L 40554 24 979) (L 40590 80 45) (L 40591 130 848);
  Path (L 40551 6 627) (L 40552 24 851) (L 40588 79 13) (L 40589 129 425);
  Path (L 40549 6 499) (L 40550 24 723) (L 40586 77 77) (L 40587 123 972);
  Path (L 40546 6 371) (L 40547 24 595) (L 40584 76 45) (L 40585 121 276);
  Path (L 40544 6 243) (L 40545 24 467) (L 40582 75 13) (L 40583 118 279);
  Path (L 40542 6 115) (L 40543 24 339) (L 40580 73 77) (L 40581 114 461);
  Path (L 40540 5 1216) (L 40541 24 211) (L 40578 72 45) (L 40579 107 785);
  Path (L 40538 5 1088) (L 40539 24 83) (L 40574 71 13) (L 40575 103 1038);
  Path (L 40536 5 960) (L 40537 23 984) (L 40573 69 111) (L 40573 69 111)].
Definition lines74 := [
  Path (L 40647 7 489) (L 40648 25 1003) (L 40683 92 112) (L 40684 190 633);
  Path (L 40645 7 361) (L 40646 25 875) (L 40681 91 14) (L 40682 189 85);
  Path (L 40643 7 233) (L 40644 25 747) (L 40679 89 78) (L 40680 163 288);
  Path (L 40641 7 105) (L 40642 25 619) (L 40677 88 46) (L 40678 162 160);
  Path (L 40639 6 1396) (L 40640 25 491) (L 40675 87 14) (L 40676 161 214);
  Path (L 40637 6 1268) (L 40638 25 363) (L 40673 85 78) (L 40674 160 163);
  Path (L 40635 6 1140) (L 40636 25 235) (L 40671 84 46) (L 40672 157 53);
  Path (L 40632 6 1012) (L 40634 25 107) (L 40669 83 14) (L 40670 155 84);
  Path (L 40630 6 884) (L 40631 24 1108) (L 40667 81 78) (L 40668 133 118);
  Path (L 40628 6 756) (L 40629 24 980) (L 40665 80 46) (L 40666 130 849);
  Path (L 40626 6 628) (L 40627 24 852) (L 40663 79 14) (L 40664 129 426);
  Path (L 40624 6 500) (L 40625 24 724) (L 40660 77 78) (L 40662 123 973);
  Path (L 40622 6 372) (L 40623 24 596) (L 40658 76 46) (L 40659 121 277);
  Path (L 40620 6 244) (L 40621 24 468) (L 40656 75 14) (L 40657 118 280);
  Path (L 40618 6 116) (L 40619 24 340) (L 40654 73 78) (L 40655 114 462);
  Path (L 40616 5 1217) (L 40617 24 212) (L 40652 72 46) (L 40653 107 786);
  Path (L 40614 5 1089) (L 40615 24 84) (L 40650 71 14) (L 40651 103 1039);
  Path (L 40612 5 961) (L 40613 23 985) (L 40649 69 112) (L 40649 69 112)].
Definition lines75 := [
  Path (L 40722 7 490) (L 40723 25 1004) (L 40758 92 114) (L 40759 190 634);
  Path (L 40720 7 362) (L 40721 25 876) (L 40756 91 15) (L 40757 189 86);
  Path (L 40718 7 234) (L 40719 25 748) (L 40754 89 79) (L 40755 163 289);
  Path (L 40715 7 106) (L 40716 25 620) (L 40752 88 47) (L 40753 162 161);
  Path (L 40713 6 1397) (L 40714 25 492) (L 40750 87 15) (L 40751 161 215);
  Path (L 40711 6 1269) (L 40712 25 364) (L 40748 85 79) (L 40749 160 164);
  Path (L 40709 6 1141) (L 40710 25 236) (L 40746 84 47) (L 40747 157 54);
  Path (L 40707 6 1013) (L 40708 25 108) (L 40743 83 15) (L 40744 155 85);
  Path (L 40705 6 885) (L 40706 24 1109) (L 40741 81 79) (L 40742 133 119);
  Path (L 40703 6 757) (L 40704 24 981) (L 40739 80 47) (L 40740 130 850);
  Path (L 40701 6 629) (L 40702 24 853) (L 40737 79 15) (L 40738 129 427);
  Path (L 40699 6 501) (L 40700 24 725) (L 40735 77 79) (L 40736 123 974);
  Path (L 40697 6 373) (L 40698 24 597) (L 40733 76 47) (L 40734 121 278);
  Path (L 40695 6 245) (L 40696 24 469) (L 40731 75 15) (L 40732 118 281);
  Path (L 40693 6 117) (L 40694 24 341) (L 40729 73 79) (L 40730 114 463);
  Path (L 40691 5 1218) (L 40692 24 213) (L 40727 72 47) (L 40728 107 787);
  Path (L 40689 5 1090) (L 40690 24 85) (L 40725 71 15) (L 40726 103 1040);
  Path (L 40687 5 962) (L 40688 23 986) (L 40724 69 113) (L 40724 69 113)].
Local Lemma checked :
  ArbCheck.verified 72%nat lines72 /\
  ArbCheck.verified 73%nat lines73 /\
  ArbCheck.verified 74%nat lines74 /\
  ArbCheck.verified 75%nat lines75.
Proof.
  apply (ArbCheck.certify [
    false;false;false;false;false;true;true;true;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;true;true;true;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;true;false;true;true;true;false;true;true;true;false;true;
    true;true;false;true;true;true;false;true;true;true;false;true;true;false;false;false;
    false;false;false;false;false;false;false;true;false;false;false;true;false;false;false;false;
    false;false;true;false;false;false;true;false;false;true;false;true;false;false;false;false;
    false;true;true;false;false;true;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;true;false;true;false;false;
    true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;true;true]).
  vm_compute. reflexivity.
Qed.
Lemma cert72 : exists r, nth_error PrfUpdate.rows 72 = Some r /\ wiring 72 r lines72.
Proof. exact (proj1 checked). Qed.
Lemma cert73 : exists r, nth_error PrfUpdate.rows 73 = Some r /\ wiring 73 r lines73.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert74 : exists r, nth_error PrfUpdate.rows 74 = Some r /\ wiring 74 r lines74.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert75 : exists r, nth_error PrfUpdate.rows 75 = Some r /\ wiring 75 r lines75.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows18.
