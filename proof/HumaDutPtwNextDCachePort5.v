From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutStqPack HumaDutExLoadRob HumaDutLdTrace.
From Huma Require Import HumaDutPtwNextLineArray HumaDutWalkNext HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextDrobCheck HumaDutPtwNextDport HumaDutPtwNextDCache.
Module PtwDCachePort5.
Import PtwDrobCheck PtwDCache.
Definition w k p n := L k (Z.to_nat p) (Z.to_nat n).
Definition table := [
((PtwDport.Port (w 339888 842 590) (w 194420 515 3) (w 339887 842 553) (w 339886 842 516) (w 385798 10 712) (w 194908 804 430) (w 339676 842 479)),(w 93062 526 277),[
  Way 63 (w 339676 842 479) (w 339675 842 442) (w 339674 842 405) (w 385671 10 585) (w 385670 10 584);
  Way 62 (w 339680 842 368) (w 339678 842 331) (w 339677 842 294) (w 385673 10 587) (w 385672 10 586);
  Way 61 (w 339683 842 257) (w 339682 842 220) (w 339681 842 183) (w 385675 10 589) (w 385674 10 588);
  Way 60 (w 339686 842 146) (w 339685 842 109) (w 339684 842 72) (w 385677 10 591) (w 385676 10 590);
  Way 59 (w 339689 842 35) (w 339688 841 160) (w 339687 841 123) (w 385679 10 593) (w 385678 10 592);
  Way 58 (w 339693 841 86) (w 339692 841 49) (w 339690 841 12) (w 385681 10 595) (w 385680 10 594);
  Way 57 (w 339696 840 244) (w 339695 840 205) (w 339694 840 166) (w 385683 10 597) (w 385682 10 596);
  Way 56 (w 339699 839 167) (w 339698 838 328) (w 339697 838 157) (w 385685 10 599) (w 385684 10 598);
  Way 55 (w 339702 837 663) (w 339701 837 290) (w 339700 836 701) (w 385687 10 601) (w 385686 10 600);
  Way 54 (w 339706 836 204) (w 339705 835 687) (w 339704 835 250) (w 385689 10 603) (w 385688 10 602);
  Way 53 (w 339709 834 551) (w 339708 834 180) (w 339707 834 75) (w 385691 10 605) (w 385690 10 604);
  Way 52 (w 339712 833 413) (w 339711 833 308) (w 339710 833 202) (w 385693 10 607) (w 385692 10 606);
  Way 51 (w 339715 833 92) (w 339714 832 480) (w 339713 832 346) (w 385695 10 609) (w 385694 10 608);
  Way 50 (w 339719 832 210) (w 339718 831 431) (w 339717 831 156) (w 385697 10 611) (w 385696 10 610);
  Way 49 (w 339723 830 875) (w 339722 830 395) (w 339721 829 886) (w 385699 10 613) (w 385698 10 612);
  Way 48 (w 339726 829 440) (w 339725 829 0) (w 339724 828 795) (w 385701 10 615) (w 385700 10 614);
  Way 47 (w 339730 828 684) (w 339728 828 575) (w 339727 828 465) (w 385703 10 617) (w 385702 10 616);
  Way 46 (w 339733 828 360) (w 339732 828 256) (w 339731 828 153) (w 385705 10 619) (w 385704 10 618);
  Way 45 (w 339736 828 49) (w 339735 827 989) (w 339734 827 882) (w 385707 10 621) (w 385706 10 620);
  Way 44 (w 339739 827 779) (w 339738 827 676) (w 339737 827 573) (w 385709 10 623) (w 385708 10 622);
  Way 43 (w 339743 827 469) (w 339742 827 331) (w 339740 827 190) (w 385711 10 625) (w 385710 10 624);
  Way 42 (w 339746 827 46) (w 339745 826 747) (w 339744 826 629) (w 385713 10 627) (w 385712 10 626);
  Way 41 (w 339749 826 500) (w 339748 826 371) (w 339747 826 232) (w 385715 10 629) (w 385714 10 628);
  Way 40 (w 339752 826 158) (w 339751 826 84) (w 339750 825 899) (w 385717 10 631) (w 385716 10 630);
  Way 39 (w 339756 825 697) (w 339755 825 622) (w 339754 825 547) (w 385719 10 633) (w 385718 10 632);
  Way 38 (w 339759 825 471) (w 339758 825 395) (w 339757 825 319) (w 385721 10 635) (w 385720 10 634);
  Way 37 (w 339762 825 174) (w 339761 825 30) (w 339760 824 887) (w 385723 10 637) (w 385722 10 636);
  Way 36 (w 339765 824 743) (w 339764 824 599) (w 339763 824 454) (w 385725 10 639) (w 385724 10 638);
  Way 35 (w 339769 824 309) (w 339768 824 164) (w 339767 824 19) (w 385727 10 641) (w 385726 10 640);
  Way 34 (w 339772 823 906) (w 339771 823 730) (w 339770 823 554) (w 385729 10 643) (w 385728 10 642);
  Way 33 (w 339775 823 378) (w 339774 823 202) (w 339773 823 26) (w 385731 10 645) (w 385730 10 644);
  Way 32 (w 339779 822 893) (w 339777 822 717) (w 339776 822 541) (w 385733 10 647) (w 385732 10 646);
  Way 31 (w 339782 822 169) (w 339781 821 944) (w 339780 821 834) (w 385735 10 649) (w 385734 10 648);
  Way 30 (w 339785 821 723) (w 339784 821 613) (w 339783 821 503) (w 385737 10 651) (w 385736 10 650);
  Way 29 (w 339789 821 392) (w 339788 821 314) (w 339787 821 236) (w 385739 10 653) (w 385738 10 652);
  Way 28 (w 339792 821 153) (w 339791 821 68) (w 339790 820 760) (w 385741 10 655) (w 385740 10 654);
  Way 27 (w 339795 820 525) (w 339794 820 356) (w 339793 820 203) (w 385743 10 657) (w 385742 10 656);
  Way 26 (w 339798 820 52) (w 339797 819 876) (w 339796 819 725) (w 385745 10 659) (w 385744 10 658);
  Way 25 (w 339802 819 573) (w 339801 819 421) (w 339800 819 270) (w 385747 10 661) (w 385746 10 660);
  Way 24 (w 339805 819 119) (w 339804 818 941) (w 339803 818 769) (w 385749 10 663) (w 385748 10 662);
  Way 23 (w 339808 818 583) (w 339807 818 291) (w 339806 817 986) (w 385751 10 665) (w 385750 10 664);
  Way 22 (w 339812 817 822) (w 339810 817 739) (w 339809 817 657) (w 385753 10 667) (w 385752 10 666);
  Way 21 (w 339815 817 574) (w 339814 817 488) (w 339813 817 403) (w 385755 10 669) (w 385754 10 668);
  Way 20 (w 339818 817 319) (w 339817 817 231) (w 339816 817 139) (w 385757 10 671) (w 385756 10 670);
  Way 19 (w 339821 817 47) (w 339820 816 827) (w 339819 816 595) (w 385759 10 673) (w 385758 10 672);
  Way 18 (w 339825 816 230) (w 339824 815 645) (w 339822 815 347) (w 385761 10 675) (w 385760 10 674);
  Way 17 (w 339828 814 207) (w 339827 812 715) (w 339826 812 414) (w 385763 10 677) (w 385762 10 676);
  Way 16 (w 339831 811 443) (w 339830 811 349) (w 339829 811 257) (w 385765 10 679) (w 385764 10 678);
  Way 15 (w 339834 811 106) (w 339833 811 16) (w 339832 810 88) (w 385767 10 681) (w 385766 10 680);
  Way 14 (w 339838 809 586) (w 339837 809 238) (w 339836 809 90) (w 385769 10 683) (w 385768 10 682);
  Way 13 (w 339841 809 9) (w 339840 808 976) (w 339839 808 823) (w 385771 10 685) (w 385770 10 684);
  Way 12 (w 339845 808 540) (w 339843 808 251) (w 339842 808 93) (w 385773 10 687) (w 385772 10 686);
  Way 11 (w 339848 807 454) (w 339847 807 417) (w 339846 807 391) (w 385775 10 689) (w 385774 10 688);
  Way 10 (w 339852 807 372) (w 339851 807 351) (w 339850 807 331) (w 385777 10 691) (w 385776 10 690);
  Way 9 (w 339855 807 310) (w 339854 807 289) (w 339853 807 269) (w 385779 10 693) (w 385778 10 692);
  Way 8 (w 339858 807 249) (w 339857 807 230) (w 339856 807 212) (w 385781 10 695) (w 385780 10 694);
  Way 7 (w 339862 807 194) (w 339860 807 176) (w 339859 807 154) (w 385783 10 697) (w 385782 10 696);
  Way 6 (w 339865 807 110) (w 339864 807 69) (w 339863 807 28) (w 385785 10 699) (w 385784 10 698);
  Way 5 (w 339868 806 834) (w 339867 806 726) (w 339866 806 700) (w 385787 10 701) (w 385786 10 700);
  Way 4 (w 339871 806 670) (w 339870 806 645) (w 339869 806 558) (w 385789 10 703) (w 385788 10 702);
  Way 3 (w 339875 806 189) (w 339874 805 579) (w 339872 805 274) (w 385791 10 705) (w 385790 10 704);
  Way 2 (w 339878 805 157) (w 339877 805 137) (w 339876 805 113) (w 385793 10 707) (w 385792 10 706);
  Way 1 (w 339881 805 88) (w 339880 805 58) (w 339879 805 20) (w 385795 10 709) (w 385794 10 708);
  Way 0 (w 339884 804 505) (w 339883 804 465) (w 339882 529 69) (w 385797 10 711) (w 385796 10 710)])].
Definition pages := map Z.to_nat [515;526;529;804;805;806;807;808;809;810;811;812;814;815;816;817;818;819;820;821;822;823;824;825;826;827;828;829;830;831;832;833;834;835;836;837;838;839;840;841;842].
Definition checked f g (r:PtwDport.port*link*list way) :=
 valid f g (fst (fst r)) (snd (fst r)) (snd r).
Lemma verified c m xs : In (c,m,xs) table -> valid cell ext c m xs=true.
Proof.
  assert (C:forallb (checked (cache cells pages) (cache inputs [9;10]%nat)) table=true)
    by (vm_compute;reflexivity).
  intro E. rewrite <- (restore pages [9;10]%nat).
  exact (proj1 (forallb_forall _ _) C _ E).
Qed.
End PtwDCachePort5.
