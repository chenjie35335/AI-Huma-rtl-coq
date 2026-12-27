From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows25.
Definition lines100 := [
  Path (L 42610 7 515) (L 42611 25 1029) (L 42646 93 41) (L 42647 190 659);
  Path (L 42608 7 387) (L 42609 25 901) (L 42644 91 40) (L 42645 189 111);
  Path (L 42606 7 259) (L 42607 25 773) (L 42642 90 8) (L 42643 163 314);
  Path (L 42604 7 131) (L 42605 25 645) (L 42640 88 72) (L 42641 162 186);
  Path (L 42602 7 3) (L 42603 25 517) (L 42638 87 40) (L 42639 161 240);
  Path (L 42599 6 1294) (L 42601 25 389) (L 42636 86 8) (L 42637 160 189);
  Path (L 42597 6 1166) (L 42598 25 261) (L 42634 84 72) (L 42635 157 79);
  Path (L 42595 6 1038) (L 42596 25 133) (L 42632 83 40) (L 42633 155 110);
  Path (L 42593 6 910) (L 42594 25 5) (L 42630 82 8) (L 42631 133 144);
  Path (L 42591 6 782) (L 42592 24 1006) (L 42627 80 72) (L 42629 130 875);
  Path (L 42589 6 654) (L 42590 24 878) (L 42625 79 40) (L 42626 129 452);
  Path (L 42587 6 526) (L 42588 24 750) (L 42623 78 8) (L 42624 123 999);
  Path (L 42585 6 398) (L 42586 24 622) (L 42621 76 72) (L 42622 121 303);
  Path (L 42583 6 270) (L 42584 24 494) (L 42619 75 40) (L 42620 118 306);
  Path (L 42581 6 142) (L 42582 24 366) (L 42617 74 8) (L 42618 114 488);
  Path (L 42579 6 14) (L 42580 24 238) (L 42615 72 72) (L 42616 107 812);
  Path (L 42577 5 1115) (L 42578 24 110) (L 42613 71 40) (L 42614 103 1065);
  Path (L 42575 5 987) (L 42576 23 1011) (L 42612 70 8) (L 42612 70 8)].
Definition lines101 := [
  Path (L 42685 7 516) (L 42686 25 1030) (L 42721 93 43) (L 42722 190 660);
  Path (L 42682 7 388) (L 42683 25 902) (L 42719 91 41) (L 42720 189 112);
  Path (L 42680 7 260) (L 42681 25 774) (L 42717 90 9) (L 42718 163 315);
  Path (L 42678 7 132) (L 42679 25 646) (L 42715 88 73) (L 42716 162 187);
  Path (L 42676 7 4) (L 42677 25 518) (L 42713 87 41) (L 42714 161 241);
  Path (L 42674 6 1295) (L 42675 25 390) (L 42710 86 9) (L 42711 160 190);
  Path (L 42672 6 1167) (L 42673 25 262) (L 42708 84 73) (L 42709 157 80);
  Path (L 42670 6 1039) (L 42671 25 134) (L 42706 83 41) (L 42707 155 111);
  Path (L 42668 6 911) (L 42669 25 6) (L 42704 82 9) (L 42705 133 145);
  Path (L 42666 6 783) (L 42667 24 1007) (L 42702 80 73) (L 42703 130 876);
  Path (L 42664 6 655) (L 42665 24 879) (L 42700 79 41) (L 42701 129 453);
  Path (L 42662 6 527) (L 42663 24 751) (L 42698 78 9) (L 42699 123 1000);
  Path (L 42660 6 399) (L 42661 24 623) (L 42696 76 73) (L 42697 121 304);
  Path (L 42658 6 271) (L 42659 24 495) (L 42694 75 41) (L 42695 118 307);
  Path (L 42656 6 143) (L 42657 24 367) (L 42692 74 9) (L 42693 114 489);
  Path (L 42654 6 15) (L 42655 24 239) (L 42690 72 73) (L 42691 107 813);
  Path (L 42651 5 1116) (L 42652 24 111) (L 42688 71 41) (L 42689 103 1066);
  Path (L 42649 5 988) (L 42650 23 1012) (L 42687 70 9) (L 42687 70 9)].
Definition lines102 := [
  Path (L 42759 7 517) (L 42760 25 1031) (L 42795 93 45) (L 42797 190 661);
  Path (L 42757 7 389) (L 42758 25 903) (L 42793 91 42) (L 42794 189 113);
  Path (L 42755 7 261) (L 42756 25 775) (L 42791 90 10) (L 42792 163 316);
  Path (L 42753 7 133) (L 42754 25 647) (L 42789 88 74) (L 42790 162 188);
  Path (L 42751 7 5) (L 42752 25 519) (L 42787 87 42) (L 42788 161 242);
  Path (L 42749 6 1296) (L 42750 25 391) (L 42785 86 10) (L 42786 160 191);
  Path (L 42747 6 1168) (L 42748 25 263) (L 42783 84 74) (L 42784 157 81);
  Path (L 42745 6 1040) (L 42746 25 135) (L 42781 83 42) (L 42782 155 112);
  Path (L 42743 6 912) (L 42744 25 7) (L 42779 82 10) (L 42780 133 146);
  Path (L 42741 6 784) (L 42742 24 1008) (L 42777 80 74) (L 42778 130 877);
  Path (L 42739 6 656) (L 42740 24 880) (L 42775 79 42) (L 42776 129 454);
  Path (L 42736 6 528) (L 42738 24 752) (L 42773 78 10) (L 42774 123 1001);
  Path (L 42734 6 400) (L 42735 24 624) (L 42771 76 74) (L 42772 121 305);
  Path (L 42732 6 272) (L 42733 24 496) (L 42769 75 42) (L 42770 118 308);
  Path (L 42730 6 144) (L 42731 24 368) (L 42767 74 10) (L 42768 114 490);
  Path (L 42728 6 16) (L 42729 24 240) (L 42764 72 74) (L 42766 107 814);
  Path (L 42726 5 1117) (L 42727 24 112) (L 42762 71 42) (L 42763 103 1067);
  Path (L 42724 5 989) (L 42725 23 1013) (L 42761 70 10) (L 42761 70 10)].
Definition lines103 := [
  Path (L 42835 7 518) (L 42836 25 1032) (L 42871 93 47) (L 42872 190 662);
  Path (L 42833 7 390) (L 42834 25 904) (L 42869 91 43) (L 42870 189 114);
  Path (L 42831 7 262) (L 42832 25 776) (L 42867 90 11) (L 42868 163 317);
  Path (L 42829 7 134) (L 42830 25 648) (L 42865 88 75) (L 42866 162 189);
  Path (L 42827 7 6) (L 42828 25 520) (L 42863 87 43) (L 42864 161 243);
  Path (L 42825 6 1297) (L 42826 25 392) (L 42861 86 11) (L 42862 160 192);
  Path (L 42823 6 1169) (L 42824 25 264) (L 42859 84 75) (L 42860 157 82);
  Path (L 42820 6 1041) (L 42821 25 136) (L 42857 83 43) (L 42858 155 113);
  Path (L 42818 6 913) (L 42819 25 8) (L 42855 82 11) (L 42856 133 147);
  Path (L 42816 6 785) (L 42817 24 1009) (L 42853 80 75) (L 42854 130 878);
  Path (L 42814 6 657) (L 42815 24 881) (L 42851 79 43) (L 42852 129 455);
  Path (L 42812 6 529) (L 42813 24 753) (L 42848 78 11) (L 42849 123 1002);
  Path (L 42809 6 401) (L 42810 24 625) (L 42846 76 75) (L 42847 121 306);
  Path (L 42807 6 273) (L 42808 24 497) (L 42844 75 43) (L 42845 118 309);
  Path (L 42805 6 145) (L 42806 24 369) (L 42842 74 11) (L 42843 114 491);
  Path (L 42803 6 17) (L 42804 24 241) (L 42840 72 75) (L 42841 107 815);
  Path (L 42801 5 1118) (L 42802 24 113) (L 42838 71 43) (L 42839 103 1068);
  Path (L 42799 5 990) (L 42800 23 1014) (L 42837 70 11) (L 42837 70 11)].
Local Lemma checked :
  ArbCheck.verified 100%nat lines100 /\
  ArbCheck.verified 101%nat lines101 /\
  ArbCheck.verified 102%nat lines102 /\
  ArbCheck.verified 103%nat lines103.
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
Lemma cert100 : exists r, nth_error PrfUpdate.rows 100 = Some r /\ wiring 100 r lines100.
Proof. exact (proj1 checked). Qed.
Lemma cert101 : exists r, nth_error PrfUpdate.rows 101 = Some r /\ wiring 101 r lines101.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert102 : exists r, nth_error PrfUpdate.rows 102 = Some r /\ wiring 102 r lines102.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert103 : exists r, nth_error PrfUpdate.rows 103 = Some r /\ wiring 103 r lines103.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows25.
