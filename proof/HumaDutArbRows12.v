From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows12.
Definition lines48 := [
  Path (L 38687 7 463) (L 38688 25 977) (L 38725 92 60) (L 38726 190 607);
  Path (L 38685 7 335) (L 38686 25 849) (L 38723 90 84) (L 38724 189 59);
  Path (L 38683 7 207) (L 38684 25 721) (L 38721 89 52) (L 38722 163 262);
  Path (L 38681 7 79) (L 38682 25 593) (L 38717 88 20) (L 38720 162 134);
  Path (L 38678 6 1370) (L 38680 25 465) (L 38715 86 84) (L 38716 161 188);
  Path (L 38676 6 1242) (L 38677 25 337) (L 38713 85 52) (L 38714 160 137);
  Path (L 38674 6 1114) (L 38675 25 209) (L 38711 84 20) (L 38712 157 27);
  Path (L 38672 6 986) (L 38673 25 81) (L 38709 82 84) (L 38710 155 58);
  Path (L 38670 6 858) (L 38671 24 1082) (L 38707 81 52) (L 38708 133 92);
  Path (L 38668 6 730) (L 38669 24 954) (L 38705 80 20) (L 38706 130 823);
  Path (L 38666 6 602) (L 38667 24 826) (L 38703 78 84) (L 38704 129 400);
  Path (L 38664 6 474) (L 38665 24 698) (L 38701 77 52) (L 38702 123 947);
  Path (L 38662 6 346) (L 38663 24 570) (L 38699 76 20) (L 38700 121 251);
  Path (L 38660 6 218) (L 38661 24 442) (L 38696 74 84) (L 38698 118 254);
  Path (L 38657 6 90) (L 38659 24 314) (L 38694 73 52) (L 38695 114 436);
  Path (L 38655 5 1191) (L 38656 24 186) (L 38692 72 20) (L 38693 107 760);
  Path (L 38653 5 1063) (L 38654 24 58) (L 38690 70 84) (L 38691 103 1013);
  Path (L 38651 5 935) (L 38652 23 959) (L 38689 69 86) (L 38689 69 86)].
Definition lines49 := [
  Path (L 38764 7 464) (L 38765 25 978) (L 38801 92 62) (L 38802 190 608);
  Path (L 38762 7 336) (L 38763 25 850) (L 38799 90 85) (L 38800 189 60);
  Path (L 38760 7 208) (L 38761 25 722) (L 38797 89 53) (L 38798 163 263);
  Path (L 38758 7 80) (L 38759 25 594) (L 38795 88 21) (L 38796 162 135);
  Path (L 38756 6 1371) (L 38757 25 466) (L 38792 86 85) (L 38793 161 189);
  Path (L 38753 6 1243) (L 38754 25 338) (L 38790 85 53) (L 38791 160 138);
  Path (L 38751 6 1115) (L 38752 25 210) (L 38788 84 21) (L 38789 157 28);
  Path (L 38749 6 987) (L 38750 25 82) (L 38786 82 85) (L 38787 155 59);
  Path (L 38747 6 859) (L 38748 24 1083) (L 38784 81 53) (L 38785 133 93);
  Path (L 38745 6 731) (L 38746 24 955) (L 38782 80 21) (L 38783 130 824);
  Path (L 38743 6 603) (L 38744 24 827) (L 38780 78 85) (L 38781 129 401);
  Path (L 38741 6 475) (L 38742 24 699) (L 38778 77 53) (L 38779 123 948);
  Path (L 38739 6 347) (L 38740 24 571) (L 38776 76 21) (L 38777 121 252);
  Path (L 38737 6 219) (L 38738 24 443) (L 38774 74 85) (L 38775 118 255);
  Path (L 38735 6 91) (L 38736 24 315) (L 38771 73 53) (L 38772 114 437);
  Path (L 38732 5 1192) (L 38733 24 187) (L 38769 72 21) (L 38770 107 761);
  Path (L 38730 5 1064) (L 38731 24 59) (L 38767 70 85) (L 38768 103 1014);
  Path (L 38728 5 936) (L 38729 23 960) (L 38766 69 87) (L 38766 69 87)].
Definition lines50 := [
  Path (L 38840 7 465) (L 38841 25 979) (L 38877 92 64) (L 38878 190 609);
  Path (L 38838 7 337) (L 38839 25 851) (L 38875 90 86) (L 38876 189 61);
  Path (L 38836 7 209) (L 38837 25 723) (L 38873 89 54) (L 38874 163 264);
  Path (L 38834 7 81) (L 38835 25 595) (L 38871 88 22) (L 38872 162 136);
  Path (L 38832 6 1372) (L 38833 25 467) (L 38868 86 86) (L 38870 161 190);
  Path (L 38829 6 1244) (L 38831 25 339) (L 38866 85 54) (L 38867 160 139);
  Path (L 38827 6 1116) (L 38828 25 211) (L 38864 84 22) (L 38865 157 29);
  Path (L 38825 6 988) (L 38826 25 83) (L 38862 82 86) (L 38863 155 60);
  Path (L 38823 6 860) (L 38824 24 1084) (L 38860 81 54) (L 38861 133 94);
  Path (L 38821 6 732) (L 38822 24 956) (L 38858 80 22) (L 38859 130 825);
  Path (L 38819 6 604) (L 38820 24 828) (L 38856 78 86) (L 38857 129 402);
  Path (L 38817 6 476) (L 38818 24 700) (L 38854 77 54) (L 38855 123 949);
  Path (L 38815 6 348) (L 38816 24 572) (L 38852 76 22) (L 38853 121 253);
  Path (L 38813 6 220) (L 38814 24 444) (L 38850 74 86) (L 38851 118 256);
  Path (L 38811 6 92) (L 38812 24 316) (L 38847 73 54) (L 38849 114 438);
  Path (L 38808 5 1193) (L 38810 24 188) (L 38845 72 22) (L 38846 107 762);
  Path (L 38806 5 1065) (L 38807 24 60) (L 38843 70 86) (L 38844 103 1015);
  Path (L 38804 5 937) (L 38805 23 961) (L 38842 69 88) (L 38842 69 88)].
Definition lines51 := [
  Path (L 38916 7 466) (L 38917 25 980) (L 38953 92 66) (L 38954 190 610);
  Path (L 38914 7 338) (L 38915 25 852) (L 38951 90 87) (L 38952 189 62);
  Path (L 38912 7 210) (L 38913 25 724) (L 38949 89 55) (L 38950 163 265);
  Path (L 38910 7 82) (L 38911 25 596) (L 38947 88 23) (L 38948 162 137);
  Path (L 38908 6 1373) (L 38909 25 468) (L 38945 86 87) (L 38946 161 191);
  Path (L 38906 6 1245) (L 38907 25 340) (L 38942 85 55) (L 38943 160 140);
  Path (L 38903 6 1117) (L 38904 25 212) (L 38940 84 23) (L 38941 157 30);
  Path (L 38901 6 989) (L 38902 25 84) (L 38938 82 87) (L 38939 155 61);
  Path (L 38899 6 861) (L 38900 24 1085) (L 38936 81 55) (L 38937 133 95);
  Path (L 38897 6 733) (L 38898 24 957) (L 38934 80 23) (L 38935 130 826);
  Path (L 38895 6 605) (L 38896 24 829) (L 38932 78 87) (L 38933 129 403);
  Path (L 38893 6 477) (L 38894 24 701) (L 38930 77 55) (L 38931 123 950);
  Path (L 38891 6 349) (L 38892 24 573) (L 38928 76 23) (L 38929 121 254);
  Path (L 38889 6 221) (L 38890 24 445) (L 38926 74 87) (L 38927 118 257);
  Path (L 38887 6 93) (L 38888 24 317) (L 38924 73 55) (L 38925 114 439);
  Path (L 38885 5 1194) (L 38886 24 189) (L 38921 72 23) (L 38922 107 763);
  Path (L 38882 5 1066) (L 38883 24 61) (L 38919 70 87) (L 38920 103 1016);
  Path (L 38880 5 938) (L 38881 23 962) (L 38918 69 89) (L 38918 69 89)].
Local Lemma checked :
  ArbCheck.verified 48%nat lines48 /\
  ArbCheck.verified 49%nat lines49 /\
  ArbCheck.verified 50%nat lines50 /\
  ArbCheck.verified 51%nat lines51.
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
Lemma cert48 : exists r, nth_error PrfUpdate.rows 48 = Some r /\ wiring 48 r lines48.
Proof. exact (proj1 checked). Qed.
Lemma cert49 : exists r, nth_error PrfUpdate.rows 49 = Some r /\ wiring 49 r lines49.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert50 : exists r, nth_error PrfUpdate.rows 50 = Some r /\ wiring 50 r lines50.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert51 : exists r, nth_error PrfUpdate.rows 51 = Some r /\ wiring 51 r lines51.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows12.
