From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows15.
Definition lines60 := [
  Path (L 39595 7 475) (L 39596 25 989) (L 39631 92 84) (L 39632 190 619);
  Path (L 39593 7 347) (L 39594 25 861) (L 39629 91 0) (L 39630 189 71);
  Path (L 39591 7 219) (L 39592 25 733) (L 39627 89 64) (L 39628 163 274);
  Path (L 39589 7 91) (L 39590 25 605) (L 39625 88 32) (L 39626 162 146);
  Path (L 39587 6 1382) (L 39588 25 477) (L 39623 87 0) (L 39624 161 200);
  Path (L 39585 6 1254) (L 39586 25 349) (L 39621 85 64) (L 39622 160 149);
  Path (L 39583 6 1126) (L 39584 25 221) (L 39619 84 32) (L 39620 157 39);
  Path (L 39581 6 998) (L 39582 25 93) (L 39617 83 0) (L 39618 155 70);
  Path (L 39579 6 870) (L 39580 24 1094) (L 39615 81 64) (L 39616 133 104);
  Path (L 39577 6 742) (L 39578 24 966) (L 39613 80 32) (L 39614 130 835);
  Path (L 39574 6 614) (L 39576 24 838) (L 39611 79 0) (L 39612 129 412);
  Path (L 39572 6 486) (L 39573 24 710) (L 39609 77 64) (L 39610 123 959);
  Path (L 39570 6 358) (L 39571 24 582) (L 39607 76 32) (L 39608 121 263);
  Path (L 39568 6 230) (L 39569 24 454) (L 39605 75 0) (L 39606 118 266);
  Path (L 39566 6 102) (L 39567 24 326) (L 39602 73 64) (L 39604 114 448);
  Path (L 39564 5 1203) (L 39565 24 198) (L 39600 72 32) (L 39601 107 772);
  Path (L 39562 5 1075) (L 39563 24 70) (L 39598 71 0) (L 39599 103 1025);
  Path (L 39560 5 947) (L 39561 23 971) (L 39597 69 98) (L 39597 69 98)].
Definition lines61 := [
  Path (L 39670 7 476) (L 39671 25 990) (L 39706 92 86) (L 39707 190 620);
  Path (L 39668 7 348) (L 39669 25 862) (L 39704 91 1) (L 39705 189 72);
  Path (L 39666 7 220) (L 39667 25 734) (L 39702 89 65) (L 39703 163 275);
  Path (L 39664 7 92) (L 39665 25 606) (L 39700 88 33) (L 39701 162 147);
  Path (L 39662 6 1383) (L 39663 25 478) (L 39698 87 1) (L 39699 161 201);
  Path (L 39660 6 1255) (L 39661 25 350) (L 39696 85 65) (L 39697 160 150);
  Path (L 39657 6 1127) (L 39658 25 222) (L 39694 84 33) (L 39695 157 40);
  Path (L 39655 6 999) (L 39656 25 94) (L 39692 83 1) (L 39693 155 71);
  Path (L 39653 6 871) (L 39654 24 1095) (L 39690 81 65) (L 39691 133 105);
  Path (L 39651 6 743) (L 39652 24 967) (L 39688 80 33) (L 39689 130 836);
  Path (L 39649 6 615) (L 39650 24 839) (L 39685 79 1) (L 39686 129 413);
  Path (L 39647 6 487) (L 39648 24 711) (L 39683 77 65) (L 39684 123 960);
  Path (L 39645 6 359) (L 39646 24 583) (L 39681 76 33) (L 39682 121 264);
  Path (L 39643 6 231) (L 39644 24 455) (L 39679 75 1) (L 39680 118 267);
  Path (L 39641 6 103) (L 39642 24 327) (L 39677 73 65) (L 39678 114 449);
  Path (L 39639 5 1204) (L 39640 24 199) (L 39675 72 33) (L 39676 107 773);
  Path (L 39637 5 1076) (L 39638 24 71) (L 39673 71 1) (L 39674 103 1026);
  Path (L 39635 5 948) (L 39636 23 972) (L 39672 69 99) (L 39672 69 99)].
Definition lines62 := [
  Path (L 39746 7 477) (L 39747 25 991) (L 39782 92 88) (L 39783 190 621);
  Path (L 39742 7 349) (L 39745 25 863) (L 39780 91 2) (L 39781 189 73);
  Path (L 39740 7 221) (L 39741 25 735) (L 39778 89 66) (L 39779 163 276);
  Path (L 39738 7 93) (L 39739 25 607) (L 39776 88 34) (L 39777 162 148);
  Path (L 39736 6 1384) (L 39737 25 479) (L 39774 87 2) (L 39775 161 202);
  Path (L 39734 6 1256) (L 39735 25 351) (L 39771 85 66) (L 39773 160 151);
  Path (L 39732 6 1128) (L 39733 25 223) (L 39769 84 34) (L 39770 157 41);
  Path (L 39730 6 1000) (L 39731 25 95) (L 39767 83 2) (L 39768 155 72);
  Path (L 39728 6 872) (L 39729 24 1096) (L 39765 81 66) (L 39766 133 106);
  Path (L 39726 6 744) (L 39727 24 968) (L 39763 80 34) (L 39764 130 837);
  Path (L 39724 6 616) (L 39725 24 840) (L 39761 79 2) (L 39762 129 414);
  Path (L 39722 6 488) (L 39723 24 712) (L 39759 77 66) (L 39760 123 961);
  Path (L 39720 6 360) (L 39721 24 584) (L 39757 76 34) (L 39758 121 265);
  Path (L 39718 6 232) (L 39719 24 456) (L 39755 75 2) (L 39756 118 268);
  Path (L 39716 6 104) (L 39717 24 328) (L 39753 73 66) (L 39754 114 450);
  Path (L 39714 5 1205) (L 39715 24 200) (L 39751 72 34) (L 39752 107 774);
  Path (L 39711 5 1077) (L 39713 24 72) (L 39749 71 2) (L 39750 103 1027);
  Path (L 39709 5 949) (L 39710 23 973) (L 39748 69 100) (L 39748 69 100)].
Definition lines63 := [
  Path (L 39820 7 478) (L 39821 25 992) (L 39858 92 90) (L 39859 190 622);
  Path (L 39818 7 350) (L 39819 25 864) (L 39855 91 3) (L 39856 189 74);
  Path (L 39816 7 222) (L 39817 25 736) (L 39853 89 67) (L 39854 163 277);
  Path (L 39814 7 94) (L 39815 25 608) (L 39851 88 35) (L 39852 162 149);
  Path (L 39812 6 1385) (L 39813 25 480) (L 39849 87 3) (L 39850 161 203);
  Path (L 39810 6 1257) (L 39811 25 352) (L 39847 85 67) (L 39848 160 152);
  Path (L 39808 6 1129) (L 39809 25 224) (L 39845 84 35) (L 39846 157 42);
  Path (L 39806 6 1001) (L 39807 25 96) (L 39843 83 3) (L 39844 155 73);
  Path (L 39804 6 873) (L 39805 24 1097) (L 39841 81 67) (L 39842 133 107);
  Path (L 39802 6 745) (L 39803 24 969) (L 39839 80 35) (L 39840 130 838);
  Path (L 39800 6 617) (L 39801 24 841) (L 39837 79 3) (L 39838 129 415);
  Path (L 39798 6 489) (L 39799 24 713) (L 39834 77 67) (L 39835 123 962);
  Path (L 39795 6 361) (L 39796 24 585) (L 39832 76 35) (L 39833 121 266);
  Path (L 39793 6 233) (L 39794 24 457) (L 39830 75 3) (L 39831 118 269);
  Path (L 39791 6 105) (L 39792 24 329) (L 39828 73 67) (L 39829 114 451);
  Path (L 39789 5 1206) (L 39790 24 201) (L 39826 72 35) (L 39827 107 775);
  Path (L 39787 5 1078) (L 39788 24 73) (L 39823 71 3) (L 39824 103 1028);
  Path (L 39785 5 950) (L 39786 23 974) (L 39822 69 101) (L 39822 69 101)].
Local Lemma checked :
  ArbCheck.verified 60%nat lines60 /\
  ArbCheck.verified 61%nat lines61 /\
  ArbCheck.verified 62%nat lines62 /\
  ArbCheck.verified 63%nat lines63.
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
Lemma cert60 : exists r, nth_error PrfUpdate.rows 60 = Some r /\ wiring 60 r lines60.
Proof. exact (proj1 checked). Qed.
Lemma cert61 : exists r, nth_error PrfUpdate.rows 61 = Some r /\ wiring 61 r lines61.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert62 : exists r, nth_error PrfUpdate.rows 62 = Some r /\ wiring 62 r lines62.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert63 : exists r, nth_error PrfUpdate.rows 63 = Some r /\ wiring 63 r lines63.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows15.
