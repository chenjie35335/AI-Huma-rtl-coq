From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows28.
Definition lines112 := [
  Path (L 43512 7 527) (L 43513 25 1041) (L 43549 93 65) (L 43550 190 671);
  Path (L 43510 7 399) (L 43511 25 913) (L 43547 91 52) (L 43548 189 123);
  Path (L 43508 7 271) (L 43509 25 785) (L 43545 90 20) (L 43546 163 326);
  Path (L 43506 7 143) (L 43507 25 657) (L 43543 88 84) (L 43544 162 198);
  Path (L 43504 7 15) (L 43505 25 529) (L 43541 87 52) (L 43542 161 252);
  Path (L 43502 6 1306) (L 43503 25 401) (L 43538 86 20) (L 43540 160 201);
  Path (L 43499 6 1178) (L 43501 25 273) (L 43536 84 84) (L 43537 157 91);
  Path (L 43497 6 1050) (L 43498 25 145) (L 43534 83 52) (L 43535 155 122);
  Path (L 43495 6 922) (L 43496 25 17) (L 43532 82 20) (L 43533 133 156);
  Path (L 43493 6 794) (L 43494 24 1018) (L 43530 80 84) (L 43531 130 887);
  Path (L 43491 6 666) (L 43492 24 890) (L 43528 79 52) (L 43529 129 464);
  Path (L 43489 6 538) (L 43490 24 762) (L 43526 78 20) (L 43527 123 1011);
  Path (L 43487 6 410) (L 43488 24 634) (L 43524 76 84) (L 43525 121 315);
  Path (L 43485 6 282) (L 43486 24 506) (L 43522 75 52) (L 43523 118 318);
  Path (L 43483 6 154) (L 43484 24 378) (L 43520 74 20) (L 43521 114 500);
  Path (L 43481 6 26) (L 43482 24 250) (L 43517 72 84) (L 43519 107 824);
  Path (L 43478 5 1127) (L 43480 24 122) (L 43515 71 52) (L 43516 103 1077);
  Path (L 43476 5 999) (L 43477 23 1023) (L 43514 70 20) (L 43514 70 20)].
Definition lines113 := [
  Path (L 43589 7 528) (L 43590 25 1042) (L 43626 93 67) (L 43627 190 672);
  Path (L 43587 7 400) (L 43588 25 914) (L 43624 91 53) (L 43625 189 124);
  Path (L 43585 7 272) (L 43586 25 786) (L 43622 90 21) (L 43623 163 327);
  Path (L 43583 7 144) (L 43584 25 658) (L 43620 88 85) (L 43621 162 199);
  Path (L 43581 7 16) (L 43582 25 530) (L 43618 87 53) (L 43619 161 253);
  Path (L 43579 6 1307) (L 43580 25 402) (L 43616 86 21) (L 43617 160 202);
  Path (L 43577 6 1179) (L 43578 25 274) (L 43613 84 85) (L 43614 157 92);
  Path (L 43574 6 1051) (L 43575 25 146) (L 43611 83 53) (L 43612 155 123);
  Path (L 43572 6 923) (L 43573 25 18) (L 43609 82 21) (L 43610 133 157);
  Path (L 43570 6 795) (L 43571 24 1019) (L 43607 80 85) (L 43608 130 888);
  Path (L 43568 6 667) (L 43569 24 891) (L 43605 79 53) (L 43606 129 465);
  Path (L 43566 6 539) (L 43567 24 763) (L 43603 78 21) (L 43604 123 1012);
  Path (L 43564 6 411) (L 43565 24 635) (L 43601 76 85) (L 43602 121 316);
  Path (L 43562 6 283) (L 43563 24 507) (L 43599 75 53) (L 43600 118 319);
  Path (L 43560 6 155) (L 43561 24 379) (L 43597 74 21) (L 43598 114 501);
  Path (L 43558 6 27) (L 43559 24 251) (L 43595 72 85) (L 43596 107 825);
  Path (L 43556 5 1128) (L 43557 24 123) (L 43592 71 53) (L 43593 103 1078);
  Path (L 43552 5 1000) (L 43553 23 1024) (L 43591 70 21) (L 43591 70 21)].
Definition lines114 := [
  Path (L 43666 7 529) (L 43667 25 1043) (L 43703 93 69) (L 43704 190 673);
  Path (L 43664 7 401) (L 43665 25 915) (L 43701 91 54) (L 43702 189 125);
  Path (L 43662 7 273) (L 43663 25 787) (L 43699 90 22) (L 43700 163 328);
  Path (L 43660 7 145) (L 43661 25 659) (L 43697 88 86) (L 43698 162 200);
  Path (L 43658 7 17) (L 43659 25 531) (L 43695 87 54) (L 43696 161 254);
  Path (L 43656 6 1308) (L 43657 25 403) (L 43693 86 22) (L 43694 160 203);
  Path (L 43654 6 1180) (L 43655 25 275) (L 43690 84 86) (L 43692 157 93);
  Path (L 43650 6 1052) (L 43653 25 147) (L 43688 83 54) (L 43689 155 124);
  Path (L 43648 6 924) (L 43649 25 19) (L 43686 82 22) (L 43687 133 158);
  Path (L 43646 6 796) (L 43647 24 1020) (L 43684 80 86) (L 43685 130 889);
  Path (L 43644 6 668) (L 43645 24 892) (L 43682 79 54) (L 43683 129 466);
  Path (L 43642 6 540) (L 43643 24 764) (L 43680 78 22) (L 43681 123 1013);
  Path (L 43640 6 412) (L 43641 24 636) (L 43678 76 86) (L 43679 121 317);
  Path (L 43638 6 284) (L 43639 24 508) (L 43676 75 54) (L 43677 118 320);
  Path (L 43636 6 156) (L 43637 24 380) (L 43674 74 22) (L 43675 114 502);
  Path (L 43634 6 28) (L 43635 24 252) (L 43672 72 86) (L 43673 107 826);
  Path (L 43632 5 1129) (L 43633 24 124) (L 43669 71 54) (L 43671 103 1079);
  Path (L 43629 5 1001) (L 43631 23 1025) (L 43668 70 22) (L 43668 70 22)].
Definition lines115 := [
  Path (L 43742 7 530) (L 43743 25 1044) (L 43779 93 71) (L 43780 190 674);
  Path (L 43740 7 402) (L 43741 25 916) (L 43777 91 55) (L 43778 189 126);
  Path (L 43738 7 274) (L 43739 25 788) (L 43775 90 23) (L 43776 163 329);
  Path (L 43736 7 146) (L 43737 25 660) (L 43773 88 87) (L 43774 162 201);
  Path (L 43734 7 18) (L 43735 25 532) (L 43771 87 55) (L 43772 161 255);
  Path (L 43732 6 1309) (L 43733 25 404) (L 43769 86 23) (L 43770 160 204);
  Path (L 43730 6 1181) (L 43731 25 276) (L 43767 84 87) (L 43768 157 94);
  Path (L 43728 6 1053) (L 43729 25 148) (L 43764 83 55) (L 43765 155 125);
  Path (L 43725 6 925) (L 43726 25 20) (L 43762 82 23) (L 43763 133 159);
  Path (L 43723 6 797) (L 43724 24 1021) (L 43760 80 87) (L 43761 130 890);
  Path (L 43721 6 669) (L 43722 24 893) (L 43758 79 55) (L 43759 129 467);
  Path (L 43719 6 541) (L 43720 24 765) (L 43756 78 23) (L 43757 123 1014);
  Path (L 43717 6 413) (L 43718 24 637) (L 43754 76 87) (L 43755 121 318);
  Path (L 43715 6 285) (L 43716 24 509) (L 43752 75 55) (L 43753 118 321);
  Path (L 43713 6 157) (L 43714 24 381) (L 43750 74 23) (L 43751 114 503);
  Path (L 43711 6 29) (L 43712 24 253) (L 43748 72 87) (L 43749 107 827);
  Path (L 43709 5 1130) (L 43710 24 125) (L 43746 71 55) (L 43747 103 1080);
  Path (L 43707 5 1002) (L 43708 23 1026) (L 43744 70 23) (L 43744 70 23)].
Local Lemma checked :
  ArbCheck.verified 112%nat lines112 /\
  ArbCheck.verified 113%nat lines113 /\
  ArbCheck.verified 114%nat lines114 /\
  ArbCheck.verified 115%nat lines115.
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
Lemma cert112 : exists r, nth_error PrfUpdate.rows 112 = Some r /\ wiring 112 r lines112.
Proof. exact (proj1 checked). Qed.
Lemma cert113 : exists r, nth_error PrfUpdate.rows 113 = Some r /\ wiring 113 r lines113.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert114 : exists r, nth_error PrfUpdate.rows 114 = Some r /\ wiring 114 r lines114.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert115 : exists r, nth_error PrfUpdate.rows 115 = Some r /\ wiring 115 r lines115.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows28.
