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
Module PtwDCachePort2.
Import PtwDrobCheck PtwDCache.
Definition w k p n := L k (Z.to_nat p) (Z.to_nat n).
Definition table := [
((PtwDport.Port (w 340532 825 694) (w 79316 566 516) (w 340531 825 619) (w 340530 825 544) (w 386191 10 1105) (w 79914 787 57) (w 340321 825 468)),(w 91450 578 60),[
  Way 63 (w 340321 825 468) (w 340320 825 392) (w 340318 825 316) (w 386060 10 974) (w 386059 10 973);
  Way 62 (w 340324 825 171) (w 340323 825 27) (w 340322 824 884) (w 386062 10 976) (w 386061 10 975);
  Way 61 (w 340327 824 740) (w 340326 824 596) (w 340325 824 451) (w 386064 10 978) (w 386063 10 977);
  Way 60 (w 340330 824 306) (w 340329 824 161) (w 340328 824 16) (w 386066 10 980) (w 386065 10 979);
  Way 59 (w 340334 823 903) (w 340333 823 727) (w 340332 823 551) (w 386068 10 982) (w 386067 10 981);
  Way 58 (w 340337 823 375) (w 340336 823 199) (w 340335 823 23) (w 386070 10 984) (w 386069 10 983);
  Way 57 (w 340340 822 890) (w 340339 822 714) (w 340338 822 538) (w 386072 10 986) (w 386071 10 985);
  Way 56 (w 340343 822 166) (w 340342 821 941) (w 340341 821 831) (w 386074 10 988) (w 386073 10 987);
  Way 55 (w 340347 821 720) (w 340346 821 610) (w 340345 821 500) (w 386076 10 990) (w 386075 10 989);
  Way 54 (w 340350 821 389) (w 340349 821 311) (w 340348 821 233) (w 386078 10 992) (w 386077 10 991);
  Way 53 (w 340353 821 150) (w 340352 821 65) (w 340351 820 757) (w 386080 10 994) (w 386079 10 993);
  Way 52 (w 340357 820 522) (w 340355 820 353) (w 340354 820 200) (w 386082 10 996) (w 386081 10 995);
  Way 51 (w 340360 820 49) (w 340359 819 873) (w 340358 819 722) (w 386084 10 998) (w 386083 10 997);
  Way 50 (w 340363 819 570) (w 340362 819 418) (w 340361 819 267) (w 386086 10 1000) (w 386085 10 999);
  Way 49 (w 340366 819 116) (w 340365 818 938) (w 340364 818 766) (w 386088 10 1002) (w 386087 10 1001);
  Way 48 (w 340370 818 580) (w 340369 818 287) (w 340367 817 982) (w 386090 10 1004) (w 386089 10 1003);
  Way 47 (w 340373 817 818) (w 340372 817 735) (w 340371 817 653) (w 386092 10 1006) (w 386091 10 1005);
  Way 46 (w 340376 817 570) (w 340375 817 484) (w 340374 817 399) (w 386094 10 1008) (w 386093 10 1007);
  Way 45 (w 340379 817 315) (w 340378 817 227) (w 340377 817 135) (w 386096 10 1010) (w 386095 10 1009);
  Way 44 (w 340383 817 43) (w 340382 816 823) (w 340381 816 591) (w 386098 10 1012) (w 386097 10 1011);
  Way 43 (w 340386 816 226) (w 340385 815 641) (w 340384 815 343) (w 386100 10 1014) (w 386099 10 1013);
  Way 42 (w 340389 814 203) (w 340388 812 711) (w 340387 812 410) (w 386102 10 1016) (w 386101 10 1015);
  Way 41 (w 340392 811 439) (w 340391 811 345) (w 340390 811 253) (w 386104 10 1018) (w 386103 10 1017);
  Way 40 (w 340396 811 102) (w 340395 811 12) (w 340394 810 84) (w 386106 10 1020) (w 386105 10 1019);
  Way 39 (w 340399 809 582) (w 340398 809 234) (w 340397 809 86) (w 386108 10 1022) (w 386107 10 1021);
  Way 38 (w 340402 809 5) (w 340401 808 972) (w 340400 808 819) (w 386110 10 1024) (w 386109 10 1023);
  Way 37 (w 340406 808 536) (w 340404 808 247) (w 340403 808 89) (w 386112 10 1026) (w 386111 10 1025);
  Way 36 (w 340409 807 450) (w 340408 807 413) (w 340407 807 387) (w 386114 10 1028) (w 386113 10 1027);
  Way 35 (w 340412 807 368) (w 340411 807 347) (w 340410 807 327) (w 386116 10 1030) (w 386115 10 1029);
  Way 34 (w 340415 807 306) (w 340414 807 285) (w 340413 807 265) (w 386118 10 1032) (w 386117 10 1031);
  Way 33 (w 340419 807 245) (w 340418 807 226) (w 340416 807 208) (w 386120 10 1034) (w 386119 10 1033);
  Way 32 (w 340423 807 190) (w 340421 807 172) (w 340420 807 150) (w 386122 10 1036) (w 386121 10 1035);
  Way 31 (w 340426 807 106) (w 340425 807 65) (w 340424 807 24) (w 386124 10 1038) (w 386123 10 1037);
  Way 30 (w 340430 806 827) (w 340429 806 718) (w 340428 806 692) (w 386126 10 1040) (w 386125 10 1039);
  Way 29 (w 340433 806 662) (w 340432 806 576) (w 340431 806 229) (w 386128 10 1042) (w 386127 10 1041);
  Way 28 (w 340436 805 593) (w 340435 805 316) (w 340434 805 201) (w 386130 10 1044) (w 386129 10 1043);
  Way 27 (w 340440 805 148) (w 340438 805 129) (w 340437 805 105) (w 386132 10 1046) (w 386131 10 1045);
  Way 26 (w 340443 805 82) (w 340442 805 52) (w 340441 805 15) (w 386134 10 1048) (w 386133 10 1047);
  Way 25 (w 340446 804 500) (w 340445 804 460) (w 340444 804 425) (w 386136 10 1050) (w 386135 10 1049);
  Way 24 (w 340449 804 378) (w 340448 804 283) (w 340447 804 191) (w 386138 10 1052) (w 386137 10 1051);
  Way 23 (w 340453 804 99) (w 340452 803 745) (w 340450 803 636) (w 386141 10 1055) (w 386140 10 1054);
  Way 22 (w 340456 803 526) (w 340455 803 354) (w 340454 803 117) (w 386143 10 1057) (w 386142 10 1056);
  Way 21 (w 340459 802 430) (w 340458 802 397) (w 340457 802 369) (w 386145 10 1059) (w 386144 10 1058);
  Way 20 (w 340462 802 84) (w 340461 801 640) (w 340460 801 492) (w 386147 10 1061) (w 386146 10 1060);
  Way 19 (w 340466 801 443) (w 340465 801 393) (w 340464 801 376) (w 386149 10 1063) (w 386148 10 1062);
  Way 18 (w 340469 801 359) (w 340468 801 216) (w 340467 801 10) (w 386151 10 1065) (w 386150 10 1064);
  Way 17 (w 340472 800 998) (w 340471 800 793) (w 340470 800 588) (w 386153 10 1067) (w 386152 10 1066);
  Way 16 (w 340475 800 383) (w 340474 800 177) (w 340473 799 160) (w 386155 10 1069) (w 386154 10 1068);
  Way 15 (w 340479 798 59) (w 340478 797 819) (w 340477 797 710) (w 386158 10 1072) (w 386157 10 1071);
  Way 14 (w 340482 797 666) (w 340481 797 495) (w 340480 797 260) (w 386160 10 1074) (w 386159 10 1073);
  Way 13 (w 340485 796 699) (w 340484 796 292) (w 340483 795 485) (w 386162 10 1076) (w 386161 10 1075);
  Way 12 (w 340489 795 205) (w 340487 795 53) (w 340486 794 880) (w 386164 10 1078) (w 386163 10 1077);
  Way 11 (w 340492 794 857) (w 340491 794 806) (w 340490 794 755) (w 386166 10 1080) (w 386165 10 1079);
  Way 10 (w 340495 794 737) (w 340494 794 719) (w 340493 794 701) (w 386168 10 1082) (w 386167 10 1081);
  Way 9 (w 340498 794 487) (w 340497 794 266) (w 340496 793 940) (w 386170 10 1084) (w 386169 10 1083);
  Way 8 (w 340502 793 728) (w 340501 793 580) (w 340499 792 1034) (w 386173 10 1087) (w 386172 10 1086);
  Way 7 (w 340505 792 495) (w 340504 791 515) (w 340503 789 243) (w 386175 10 1089) (w 386174 10 1088);
  Way 6 (w 340508 788 202) (w 340507 788 19) (w 340506 787 918) (w 386177 10 1091) (w 386176 10 1090);
  Way 5 (w 340512 787 871) (w 340511 787 826) (w 340510 787 801) (w 386179 10 1093) (w 386178 10 1092);
  Way 4 (w 340515 787 772) (w 340514 787 748) (w 340513 787 684) (w 386181 10 1095) (w 386180 10 1094);
  Way 3 (w 340518 787 574) (w 340517 787 488) (w 340516 787 371) (w 386183 10 1097) (w 386182 10 1096);
  Way 2 (w 340522 787 240) (w 340520 787 197) (w 340519 787 169) (w 386186 10 1100) (w 386184 10 1098);
  Way 1 (w 340525 787 148) (w 340524 787 131) (w 340523 787 114) (w 386188 10 1102) (w 386187 10 1101);
  Way 0 (w 340528 787 95) (w 340527 787 76) (w 340526 582 147) (w 386190 10 1104) (w 386189 10 1103)])].
Definition pages := map Z.to_nat [566;578;582;787;788;789;791;792;793;794;795;796;797;798;799;800;801;802;803;804;805;806;807;808;809;810;811;812;814;815;816;817;818;819;820;821;822;823;824;825].
Definition checked f g (r:PtwDport.port*link*list way) :=
 valid f g (fst (fst r)) (snd (fst r)) (snd r).
Lemma verified c m xs : In (c,m,xs) table -> valid cell ext c m xs=true.
Proof.
  assert (C:forallb (checked (cache cells pages) (cache inputs [9;10]%nat)) table=true)
    by (vm_compute;reflexivity).
  intro E. rewrite <- (restore pages [9;10]%nat).
  exact (proj1 (forallb_forall _ _) C _ E).
Qed.
End PtwDCachePort2.
