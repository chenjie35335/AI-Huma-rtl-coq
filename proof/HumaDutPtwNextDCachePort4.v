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
Module PtwDCachePort4.
Import PtwDrobCheck PtwDCache.
Definition w k p n := L k (Z.to_nat p) (Z.to_nat n).
Definition table := [
((PtwDport.Port (w 340102 838 327) (w 162337 514 282) (w 340101 838 156) (w 340100 837 662) (w 385928 10 842) (w 162834 800 387) (w 339891 837 289)),(w 92518 526 276),[
  Way 63 (w 339891 837 289) (w 339890 836 700) (w 339889 836 203) (w 385800 10 714) (w 385799 10 713);
  Way 62 (w 339894 835 686) (w 339893 835 249) (w 339892 834 550) (w 385802 10 716) (w 385801 10 715);
  Way 61 (w 339897 834 179) (w 339896 834 74) (w 339895 833 412) (w 385804 10 718) (w 385803 10 717);
  Way 60 (w 339901 833 307) (w 339900 833 201) (w 339899 833 91) (w 385806 10 720) (w 385805 10 719);
  Way 59 (w 339904 832 479) (w 339903 832 345) (w 339902 832 209) (w 385808 10 722) (w 385807 10 721);
  Way 58 (w 339907 831 430) (w 339906 831 155) (w 339905 830 874) (w 385810 10 724) (w 385809 10 723);
  Way 57 (w 339911 830 394) (w 339909 829 885) (w 339908 829 439) (w 385812 10 726) (w 385811 10 725);
  Way 56 (w 339914 828 1030) (w 339913 828 794) (w 339912 828 683) (w 385814 10 728) (w 385813 10 727);
  Way 55 (w 339917 828 574) (w 339916 828 464) (w 339915 828 359) (w 385816 10 730) (w 385815 10 729);
  Way 54 (w 339920 828 255) (w 339919 828 152) (w 339918 828 48) (w 385818 10 732) (w 385817 10 731);
  Way 53 (w 339924 827 988) (w 339923 827 881) (w 339921 827 778) (w 385820 10 734) (w 385819 10 733);
  Way 52 (w 339927 827 675) (w 339926 827 572) (w 339925 827 468) (w 385822 10 736) (w 385821 10 735);
  Way 51 (w 339930 827 330) (w 339929 827 189) (w 339928 827 45) (w 385824 10 738) (w 385823 10 737);
  Way 50 (w 339933 826 746) (w 339932 826 628) (w 339931 826 499) (w 385826 10 740) (w 385825 10 739);
  Way 49 (w 339937 826 370) (w 339936 826 231) (w 339935 826 157) (w 385828 10 742) (w 385827 10 741);
  Way 48 (w 339940 826 83) (w 339939 825 898) (w 339938 825 696) (w 385830 10 744) (w 385829 10 743);
  Way 47 (w 339943 825 621) (w 339942 825 546) (w 339941 825 470) (w 385832 10 746) (w 385831 10 745);
  Way 46 (w 339946 825 394) (w 339945 825 318) (w 339944 825 173) (w 385834 10 748) (w 385833 10 747);
  Way 45 (w 339950 825 29) (w 339949 824 886) (w 339948 824 742) (w 385836 10 750) (w 385835 10 749);
  Way 44 (w 339953 824 598) (w 339952 824 453) (w 339951 824 308) (w 385838 10 752) (w 385837 10 751);
  Way 43 (w 339956 824 163) (w 339955 824 18) (w 339954 823 905) (w 385840 10 754) (w 385839 10 753);
  Way 42 (w 339960 823 729) (w 339958 823 553) (w 339957 823 377) (w 385842 10 756) (w 385841 10 755);
  Way 41 (w 339963 823 201) (w 339962 823 25) (w 339961 822 892) (w 385844 10 758) (w 385843 10 757);
  Way 40 (w 339966 822 716) (w 339965 822 540) (w 339964 822 168) (w 385846 10 760) (w 385845 10 759);
  Way 39 (w 339969 821 943) (w 339968 821 833) (w 339967 821 722) (w 385848 10 762) (w 385847 10 761);
  Way 38 (w 339973 821 612) (w 339972 821 502) (w 339970 821 391) (w 385850 10 764) (w 385849 10 763);
  Way 37 (w 339976 821 313) (w 339975 821 235) (w 339974 821 152) (w 385852 10 766) (w 385851 10 765);
  Way 36 (w 339979 821 67) (w 339978 820 759) (w 339977 820 524) (w 385854 10 768) (w 385853 10 767);
  Way 35 (w 339982 820 355) (w 339981 820 202) (w 339980 820 51) (w 385856 10 770) (w 385855 10 769);
  Way 34 (w 339986 819 875) (w 339985 819 724) (w 339984 819 572) (w 385858 10 772) (w 385857 10 771);
  Way 33 (w 339989 819 420) (w 339988 819 269) (w 339987 819 118) (w 385860 10 774) (w 385859 10 773);
  Way 32 (w 339992 818 940) (w 339991 818 768) (w 339990 818 582) (w 385862 10 776) (w 385861 10 775);
  Way 31 (w 339995 818 290) (w 339994 817 985) (w 339993 817 821) (w 385864 10 778) (w 385863 10 777);
  Way 30 (w 339999 817 738) (w 339998 817 656) (w 339997 817 573) (w 385866 10 780) (w 385865 10 779);
  Way 29 (w 340002 817 487) (w 340001 817 402) (w 340000 817 318) (w 385868 10 782) (w 385867 10 781);
  Way 28 (w 340005 817 230) (w 340004 817 138) (w 340003 817 46) (w 385870 10 784) (w 385869 10 783);
  Way 27 (w 340010 816 826) (w 340007 816 594) (w 340006 816 229) (w 385873 10 787) (w 385871 10 785);
  Way 26 (w 340013 815 644) (w 340012 815 346) (w 340011 814 206) (w 385875 10 789) (w 385874 10 788);
  Way 25 (w 340016 812 714) (w 340015 812 413) (w 340014 811 442) (w 385877 10 791) (w 385876 10 790);
  Way 24 (w 340019 811 348) (w 340018 811 256) (w 340017 811 105) (w 385879 10 793) (w 385878 10 792);
  Way 23 (w 340023 811 15) (w 340022 810 87) (w 340020 809 585) (w 385881 10 795) (w 385880 10 794);
  Way 22 (w 340026 809 237) (w 340025 809 89) (w 340024 809 8) (w 385883 10 797) (w 385882 10 796);
  Way 21 (w 340029 808 975) (w 340028 808 822) (w 340027 808 539) (w 385885 10 799) (w 385884 10 798);
  Way 20 (w 340032 808 250) (w 340031 808 92) (w 340030 807 453) (w 385887 10 801) (w 385886 10 800);
  Way 19 (w 340036 807 416) (w 340035 807 390) (w 340034 807 371) (w 385889 10 803) (w 385888 10 802);
  Way 18 (w 340039 807 350) (w 340038 807 330) (w 340037 807 309) (w 385891 10 805) (w 385890 10 804);
  Way 17 (w 340042 807 288) (w 340041 807 268) (w 340040 807 248) (w 385893 10 807) (w 385892 10 806);
  Way 16 (w 340045 807 229) (w 340044 807 211) (w 340043 807 193) (w 385895 10 809) (w 385894 10 808);
  Way 15 (w 340049 807 175) (w 340048 807 153) (w 340047 807 109) (w 385897 10 811) (w 385896 10 810);
  Way 14 (w 340052 807 68) (w 340051 807 27) (w 340050 806 833) (w 385899 10 813) (w 385898 10 812);
  Way 13 (w 340055 806 725) (w 340054 806 699) (w 340053 806 669) (w 385901 10 815) (w 385900 10 814);
  Way 12 (w 340059 806 643) (w 340057 806 296) (w 340056 806 58) (w 385903 10 817) (w 385902 10 816);
  Way 11 (w 340062 805 448) (w 340061 805 270) (w 340060 805 154) (w 385905 10 819) (w 385904 10 818);
  Way 10 (w 340065 805 134) (w 340064 805 110) (w 340063 805 85) (w 385907 10 821) (w 385906 10 820);
  Way 9 (w 340068 805 55) (w 340067 805 18) (w 340066 804 503) (w 385909 10 823) (w 385908 10 822);
  Way 8 (w 340072 804 463) (w 340071 804 428) (w 340069 804 381) (w 385911 10 825) (w 385910 10 824);
  Way 7 (w 340075 804 349) (w 340074 804 257) (w 340073 804 165) (w 385913 10 827) (w 385912 10 826);
  Way 6 (w 340078 804 55) (w 340077 803 702) (w 340076 803 592) (w 385915 10 829) (w 385914 10 828);
  Way 5 (w 340081 803 420) (w 340080 803 183) (w 340079 803 26) (w 385917 10 831) (w 385916 10 830);
  Way 4 (w 340085 802 400) (w 340084 802 373) (w 340083 802 348) (w 385919 10 833) (w 385918 10 832);
  Way 3 (w 340088 802 43) (w 340087 801 625) (w 340086 801 449) (w 385921 10 835) (w 385920 10 834);
  Way 2 (w 340092 801 398) (w 340090 801 381) (w 340089 801 364) (w 385923 10 837) (w 385922 10 836);
  Way 1 (w 340095 801 221) (w 340094 801 15) (w 340093 800 1002) (w 385925 10 839) (w 385924 10 838);
  Way 0 (w 340099 800 797) (w 340098 800 592) (w 340097 529 4) (w 385927 10 841) (w 385926 10 840)])].
Definition pages := map Z.to_nat [514;526;529;800;801;802;803;804;805;806;807;808;809;810;811;812;814;815;816;817;818;819;820;821;822;823;824;825;826;827;828;829;830;831;832;833;834;835;836;837;838].
Definition checked f g (r:PtwDport.port*link*list way) :=
 valid f g (fst (fst r)) (snd (fst r)) (snd r).
Lemma verified c m xs : In (c,m,xs) table -> valid cell ext c m xs=true.
Proof.
  assert (C:forallb (checked (cache cells pages) (cache inputs [9;10]%nat)) table=true)
    by (vm_compute;reflexivity).
  intro E. rewrite <- (restore pages [9;10]%nat).
  exact (proj1 (forallb_forall _ _) C _ E).
Qed.
End PtwDCachePort4.
