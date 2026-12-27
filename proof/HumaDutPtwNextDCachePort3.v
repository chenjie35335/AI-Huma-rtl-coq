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
Module PtwDCachePort3.
Import PtwDrobCheck PtwDCache.
Definition w k p n := L k (Z.to_nat p) (Z.to_nat n).
Definition table := [
((PtwDport.Port (w 340317 828 793) (w 119368 566 933) (w 340316 828 682) (w 340315 828 573) (w 386058 10 972) (w 119979 793 582) (w 340105 828 463)),(w 91978 578 190),[
  Way 63 (w 340105 828 463) (w 340104 828 358) (w 340103 828 254) (w 385930 10 844) (w 385929 10 843);
  Way 62 (w 340109 828 151) (w 340107 828 47) (w 340106 827 987) (w 385932 10 846) (w 385931 10 845);
  Way 61 (w 340112 827 880) (w 340111 827 777) (w 340110 827 674) (w 385934 10 848) (w 385933 10 847);
  Way 60 (w 340115 827 571) (w 340114 827 467) (w 340113 827 329) (w 385936 10 850) (w 385935 10 849);
  Way 59 (w 340118 827 188) (w 340117 827 44) (w 340116 826 745) (w 385938 10 852) (w 385937 10 851);
  Way 58 (w 340122 826 627) (w 340121 826 498) (w 340119 826 369) (w 385940 10 854) (w 385939 10 853);
  Way 57 (w 340125 826 230) (w 340124 826 156) (w 340123 826 82) (w 385942 10 856) (w 385941 10 855);
  Way 56 (w 340128 825 897) (w 340127 825 695) (w 340126 825 620) (w 385944 10 858) (w 385943 10 857);
  Way 55 (w 340131 825 545) (w 340130 825 469) (w 340129 825 393) (w 385946 10 860) (w 385945 10 859);
  Way 54 (w 340137 825 317) (w 340136 825 172) (w 340135 825 28) (w 385949 10 863) (w 385948 10 862);
  Way 53 (w 340140 824 885) (w 340139 824 741) (w 340138 824 597) (w 385951 10 865) (w 385950 10 864);
  Way 52 (w 340143 824 452) (w 340142 824 307) (w 340141 824 162) (w 385953 10 867) (w 385952 10 866);
  Way 51 (w 340146 824 17) (w 340145 823 904) (w 340144 823 728) (w 385955 10 869) (w 385954 10 868);
  Way 50 (w 340150 823 552) (w 340149 823 376) (w 340148 823 200) (w 385957 10 871) (w 385956 10 870);
  Way 49 (w 340153 823 24) (w 340152 822 891) (w 340151 822 715) (w 385959 10 873) (w 385958 10 872);
  Way 48 (w 340156 822 539) (w 340155 822 167) (w 340154 821 942) (w 385961 10 875) (w 385960 10 874);
  Way 47 (w 340160 821 832) (w 340158 821 721) (w 340157 821 611) (w 385963 10 877) (w 385962 10 876);
  Way 46 (w 340163 821 501) (w 340162 821 390) (w 340161 821 312) (w 385965 10 879) (w 385964 10 878);
  Way 45 (w 340166 821 234) (w 340165 821 151) (w 340164 821 66) (w 385967 10 881) (w 385966 10 880);
  Way 44 (w 340169 820 758) (w 340168 820 523) (w 340167 820 354) (w 385969 10 883) (w 385968 10 882);
  Way 43 (w 340173 820 201) (w 340172 820 50) (w 340170 819 874) (w 385971 10 885) (w 385970 10 884);
  Way 42 (w 340176 819 723) (w 340175 819 571) (w 340174 819 419) (w 385973 10 887) (w 385972 10 886);
  Way 41 (w 340179 819 268) (w 340178 819 117) (w 340177 818 939) (w 385975 10 889) (w 385974 10 888);
  Way 40 (w 340182 818 767) (w 340181 818 581) (w 340180 818 288) (w 385977 10 891) (w 385976 10 890);
  Way 39 (w 340186 817 983) (w 340185 817 819) (w 340184 817 736) (w 385979 10 893) (w 385978 10 892);
  Way 38 (w 340189 817 654) (w 340188 817 571) (w 340187 817 485) (w 385981 10 895) (w 385980 10 894);
  Way 37 (w 340192 817 400) (w 340191 817 316) (w 340190 817 228) (w 385983 10 897) (w 385982 10 896);
  Way 36 (w 340195 817 136) (w 340194 817 44) (w 340193 816 824) (w 385985 10 899) (w 385984 10 898);
  Way 35 (w 340199 816 592) (w 340198 816 227) (w 340197 815 642) (w 385987 10 901) (w 385986 10 900);
  Way 34 (w 340202 815 344) (w 340201 814 204) (w 340200 812 712) (w 385989 10 903) (w 385988 10 902);
  Way 33 (w 340205 812 411) (w 340204 811 440) (w 340203 811 346) (w 385991 10 905) (w 385990 10 904);
  Way 32 (w 340209 811 254) (w 340207 811 103) (w 340206 811 13) (w 385993 10 907) (w 385992 10 906);
  Way 31 (w 340212 810 85) (w 340211 809 583) (w 340210 809 235) (w 385995 10 909) (w 385994 10 908);
  Way 30 (w 340215 809 87) (w 340214 809 6) (w 340213 808 973) (w 385997 10 911) (w 385996 10 910);
  Way 29 (w 340218 808 820) (w 340217 808 537) (w 340216 808 248) (w 385999 10 913) (w 385998 10 912);
  Way 28 (w 340222 808 90) (w 340221 807 451) (w 340219 807 414) (w 386001 10 915) (w 386000 10 914);
  Way 27 (w 340225 807 388) (w 340224 807 369) (w 340223 807 348) (w 386003 10 917) (w 386002 10 916);
  Way 26 (w 340228 807 328) (w 340227 807 307) (w 340226 807 286) (w 386005 10 919) (w 386004 10 918);
  Way 25 (w 340231 807 266) (w 340230 807 246) (w 340229 807 227) (w 386007 10 921) (w 386006 10 920);
  Way 24 (w 340235 807 209) (w 340234 807 191) (w 340233 807 173) (w 386009 10 923) (w 386008 10 922);
  Way 23 (w 340238 807 151) (w 340237 807 107) (w 340236 807 66) (w 386011 10 925) (w 386010 10 924);
  Way 22 (w 340241 807 25) (w 340240 806 828) (w 340239 806 719) (w 386013 10 927) (w 386012 10 926);
  Way 21 (w 340244 806 693) (w 340243 806 663) (w 340242 806 577) (w 386015 10 929) (w 386014 10 928);
  Way 20 (w 340248 806 230) (w 340247 805 594) (w 340246 805 317) (w 386017 10 931) (w 386016 10 930);
  Way 19 (w 340251 805 202) (w 340250 805 149) (w 340249 805 130) (w 386019 10 933) (w 386018 10 932);
  Way 18 (w 340254 805 106) (w 340253 805 83) (w 340252 805 53) (w 386021 10 935) (w 386020 10 934);
  Way 17 (w 340258 805 16) (w 340256 804 501) (w 340255 804 461) (w 386023 10 937) (w 386022 10 936);
  Way 16 (w 340261 804 426) (w 340260 804 379) (w 340259 804 284) (w 386025 10 939) (w 386024 10 938);
  Way 15 (w 340264 804 192) (w 340263 804 100) (w 340262 803 746) (w 386027 10 941) (w 386026 10 940);
  Way 14 (w 340267 803 637) (w 340266 803 527) (w 340265 803 355) (w 386029 10 943) (w 386028 10 942);
  Way 13 (w 340271 803 118) (w 340270 802 431) (w 340268 802 398) (w 386031 10 945) (w 386030 10 944);
  Way 12 (w 340274 802 370) (w 340273 802 85) (w 340272 801 641) (w 386033 10 947) (w 386032 10 946);
  Way 11 (w 340277 801 493) (w 340276 801 444) (w 340275 801 394) (w 386035 10 949) (w 386034 10 948);
  Way 10 (w 340280 801 377) (w 340279 801 360) (w 340278 801 217) (w 386037 10 951) (w 386036 10 950);
  Way 9 (w 340284 801 11) (w 340283 800 999) (w 340282 800 794) (w 386039 10 953) (w 386038 10 952);
  Way 8 (w 340287 800 589) (w 340286 800 384) (w 340285 800 178) (w 386041 10 955) (w 386040 10 954);
  Way 7 (w 340290 799 161) (w 340289 798 60) (w 340288 797 820) (w 386043 10 957) (w 386042 10 956);
  Way 6 (w 340293 797 711) (w 340292 797 667) (w 340291 797 496) (w 386045 10 959) (w 386044 10 958);
  Way 5 (w 340297 797 261) (w 340296 796 700) (w 340295 796 293) (w 386047 10 961) (w 386046 10 960);
  Way 4 (w 340301 795 486) (w 340300 795 334) (w 340299 795 182) (w 386049 10 963) (w 386048 10 962);
  Way 3 (w 340304 795 9) (w 340303 794 862) (w 340302 794 811) (w 386051 10 965) (w 386050 10 964);
  Way 2 (w 340308 794 758) (w 340306 794 740) (w 340305 794 722) (w 386053 10 967) (w 386052 10 966);
  Way 1 (w 340311 794 704) (w 340310 794 490) (w 340309 794 268) (w 386055 10 969) (w 386054 10 968);
  Way 0 (w 340314 793 942) (w 340313 793 730) (w 340312 584 3) (w 386057 10 971) (w 386056 10 970)])].
Definition pages := map Z.to_nat [566;578;584;793;794;795;796;797;798;799;800;801;802;803;804;805;806;807;808;809;810;811;812;814;815;816;817;818;819;820;821;822;823;824;825;826;827;828].
Definition checked f g (r:PtwDport.port*link*list way) :=
 valid f g (fst (fst r)) (snd (fst r)) (snd r).
Lemma verified c m xs : In (c,m,xs) table -> valid cell ext c m xs=true.
Proof.
  assert (C:forallb (checked (cache cells pages) (cache inputs [9;10]%nat)) table=true)
    by (vm_compute;reflexivity).
  intro E. rewrite <- (restore pages [9;10]%nat).
  exact (proj1 (forallb_forall _ _) C _ E).
Qed.
End PtwDCachePort3.
