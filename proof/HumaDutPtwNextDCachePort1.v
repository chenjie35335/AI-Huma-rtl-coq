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
Module PtwDCachePort1.
Import PtwDrobCheck PtwDCache.
Definition w k p n := L k (Z.to_nat p) (Z.to_nat n).
Definition table := [
((PtwDport.Port (w 340748 821 940) (w 25004 566 102) (w 340747 821 830) (w 340746 821 719) (w 386327 10 1241) (w 25580 781 330) (w 340535 821 609)),(w 90902 577 645),[
  Way 63 (w 340535 821 609) (w 340534 821 499) (w 340533 821 388) (w 386193 10 1107) (w 386192 10 1106);
  Way 62 (w 340538 821 310) (w 340537 821 232) (w 340536 821 149) (w 386195 10 1109) (w 386194 10 1108);
  Way 61 (w 340541 821 64) (w 340540 820 756) (w 340539 820 521) (w 386197 10 1111) (w 386196 10 1110);
  Way 60 (w 340545 820 352) (w 340544 820 199) (w 340543 820 48) (w 386200 10 1114) (w 386199 10 1113);
  Way 59 (w 340549 819 872) (w 340548 819 721) (w 340547 819 569) (w 386202 10 1116) (w 386201 10 1115);
  Way 58 (w 340553 819 417) (w 340552 819 266) (w 340550 819 115) (w 386204 10 1118) (w 386203 10 1117);
  Way 57 (w 340556 818 937) (w 340555 818 765) (w 340554 818 579) (w 386206 10 1120) (w 386205 10 1119);
  Way 56 (w 340559 818 286) (w 340558 817 981) (w 340557 817 817) (w 386208 10 1122) (w 386207 10 1121);
  Way 55 (w 340562 817 734) (w 340561 817 652) (w 340560 817 569) (w 386210 10 1124) (w 386209 10 1123);
  Way 54 (w 340566 817 483) (w 340565 817 398) (w 340564 817 314) (w 386213 10 1127) (w 386212 10 1126);
  Way 53 (w 340569 817 226) (w 340568 817 134) (w 340567 817 42) (w 386215 10 1129) (w 386214 10 1128);
  Way 52 (w 340572 816 822) (w 340571 816 590) (w 340570 816 225) (w 386217 10 1131) (w 386216 10 1130);
  Way 51 (w 340575 815 640) (w 340574 815 342) (w 340573 814 202) (w 386219 10 1133) (w 386218 10 1132);
  Way 50 (w 340578 812 710) (w 340577 812 409) (w 340576 811 438) (w 386221 10 1135) (w 386220 10 1134);
  Way 49 (w 340582 811 344) (w 340581 811 252) (w 340580 811 101) (w 386223 10 1137) (w 386222 10 1136);
  Way 48 (w 340585 811 11) (w 340584 810 83) (w 340583 809 581) (w 386225 10 1139) (w 386224 10 1138);
  Way 47 (w 340589 809 233) (w 340587 809 85) (w 340586 809 4) (w 386227 10 1141) (w 386226 10 1140);
  Way 46 (w 340592 808 971) (w 340591 808 818) (w 340590 808 535) (w 386229 10 1143) (w 386228 10 1142);
  Way 45 (w 340595 808 246) (w 340594 808 88) (w 340593 807 449) (w 386231 10 1145) (w 386230 10 1144);
  Way 44 (w 340599 807 412) (w 340598 807 386) (w 340597 807 367) (w 386233 10 1147) (w 386232 10 1146);
  Way 43 (w 340602 807 346) (w 340601 807 326) (w 340600 807 305) (w 386235 10 1149) (w 386234 10 1148);
  Way 42 (w 340605 807 284) (w 340604 807 264) (w 340603 807 244) (w 386237 10 1151) (w 386236 10 1150);
  Way 41 (w 340608 807 225) (w 340607 807 207) (w 340606 807 189) (w 386239 10 1153) (w 386238 10 1152);
  Way 40 (w 340611 807 171) (w 340610 807 149) (w 340609 807 105) (w 386241 10 1155) (w 386240 10 1154);
  Way 39 (w 340615 807 64) (w 340614 807 23) (w 340613 806 826) (w 386243 10 1157) (w 386242 10 1156);
  Way 38 (w 340618 806 717) (w 340617 806 691) (w 340616 806 661) (w 386245 10 1159) (w 386244 10 1158);
  Way 37 (w 340621 806 575) (w 340620 806 228) (w 340619 805 592) (w 386247 10 1161) (w 386246 10 1160);
  Way 36 (w 340624 805 315) (w 340623 805 200) (w 340622 805 147) (w 386249 10 1163) (w 386248 10 1162);
  Way 35 (w 340627 805 128) (w 340626 805 104) (w 340625 805 81) (w 386251 10 1165) (w 386250 10 1164);
  Way 34 (w 340631 805 51) (w 340630 805 14) (w 340629 804 499) (w 386253 10 1167) (w 386252 10 1166);
  Way 33 (w 340634 804 459) (w 340633 804 424) (w 340632 804 377) (w 386255 10 1169) (w 386254 10 1168);
  Way 32 (w 340637 804 282) (w 340636 804 190) (w 340635 804 98) (w 386257 10 1171) (w 386256 10 1170);
  Way 31 (w 340640 803 744) (w 340639 803 635) (w 340638 803 525) (w 386259 10 1173) (w 386258 10 1172);
  Way 30 (w 340644 803 353) (w 340643 803 116) (w 340642 802 429) (w 386261 10 1175) (w 386260 10 1174);
  Way 29 (w 340647 802 396) (w 340646 802 368) (w 340645 802 83) (w 386263 10 1177) (w 386262 10 1176);
  Way 28 (w 340651 801 639) (w 340650 801 491) (w 340648 801 442) (w 386265 10 1179) (w 386264 10 1178);
  Way 27 (w 340654 801 392) (w 340653 801 375) (w 340652 801 358) (w 386267 10 1181) (w 386266 10 1180);
  Way 26 (w 340657 801 215) (w 340656 801 9) (w 340655 800 997) (w 386269 10 1183) (w 386268 10 1182);
  Way 25 (w 340660 800 792) (w 340659 800 587) (w 340658 800 382) (w 386271 10 1185) (w 386270 10 1184);
  Way 24 (w 340664 800 176) (w 340663 799 159) (w 340662 798 58) (w 386273 10 1187) (w 386272 10 1186);
  Way 23 (w 340667 797 818) (w 340666 797 709) (w 340665 797 665) (w 386275 10 1189) (w 386274 10 1188);
  Way 22 (w 340671 797 494) (w 340669 797 259) (w 340668 796 698) (w 386277 10 1191) (w 386276 10 1190);
  Way 21 (w 340674 796 291) (w 340673 795 484) (w 340672 795 204) (w 386279 10 1193) (w 386278 10 1192);
  Way 20 (w 340678 795 52) (w 340677 794 879) (w 340676 794 856) (w 386281 10 1195) (w 386280 10 1194);
  Way 19 (w 340681 794 805) (w 340680 794 754) (w 340679 794 736) (w 386283 10 1197) (w 386282 10 1196);
  Way 18 (w 340685 794 718) (w 340684 794 700) (w 340682 794 486) (w 386286 10 1200) (w 386285 10 1199);
  Way 17 (w 340688 794 265) (w 340687 793 939) (w 340686 793 727) (w 386288 10 1202) (w 386287 10 1201);
  Way 16 (w 340691 793 579) (w 340690 792 1033) (w 340689 792 494) (w 386290 10 1204) (w 386289 10 1203);
  Way 15 (w 340695 791 514) (w 340694 789 242) (w 340693 788 201) (w 386293 10 1207) (w 386292 10 1206);
  Way 14 (w 340698 788 18) (w 340697 787 917) (w 340696 787 870) (w 386295 10 1209) (w 386294 10 1208);
  Way 13 (w 340701 787 825) (w 340700 787 800) (w 340699 787 771) (w 386297 10 1211) (w 386296 10 1210);
  Way 12 (w 340705 787 747) (w 340703 787 683) (w 340702 787 573) (w 386299 10 1213) (w 386298 10 1212);
  Way 11 (w 340708 787 487) (w 340707 787 370) (w 340706 787 239) (w 386301 10 1215) (w 386300 10 1214);
  Way 10 (w 340711 787 196) (w 340710 787 168) (w 340709 787 147) (w 386303 10 1217) (w 386302 10 1216);
  Way 9 (w 340715 787 130) (w 340714 787 113) (w 340713 787 94) (w 386306 10 1220) (w 386305 10 1219);
  Way 8 (w 340718 787 75) (w 340717 787 55) (w 340716 787 34) (w 386308 10 1222) (w 386307 10 1221);
  Way 7 (w 340722 787 13) (w 340720 786 257) (w 340719 786 221) (w 386311 10 1225) (w 386309 10 1223);
  Way 6 (w 340725 786 200) (w 340724 786 174) (w 340723 786 154) (w 386313 10 1227) (w 386312 10 1226);
  Way 5 (w 340728 786 134) (w 340727 786 111) (w 340726 786 88) (w 386315 10 1229) (w 386314 10 1228);
  Way 4 (w 340731 786 61) (w 340730 786 33) (w 340729 786 8) (w 386317 10 1231) (w 386316 10 1230);
  Way 3 (w 340735 784 267) (w 340734 784 237) (w 340732 784 51) (w 386319 10 1233) (w 386318 10 1232);
  Way 2 (w 340738 783 179) (w 340737 783 31) (w 340736 782 760) (w 386321 10 1235) (w 386320 10 1234);
  Way 1 (w 340741 782 612) (w 340740 782 463) (w 340739 782 183) (w 386323 10 1237) (w 386322 10 1236);
  Way 0 (w 340745 781 1031) (w 340744 781 736) (w 340743 581 106) (w 386326 10 1240) (w 386325 10 1239)])].
Definition pages := map Z.to_nat [566;577;581;781;782;783;784;786;787;788;789;791;792;793;794;795;796;797;798;799;800;801;802;803;804;805;806;807;808;809;810;811;812;814;815;816;817;818;819;820;821].
Definition checked f g (r:PtwDport.port*link*list way) :=
 valid f g (fst (fst r)) (snd (fst r)) (snd r).
Lemma verified c m xs : In (c,m,xs) table -> valid cell ext c m xs=true.
Proof.
  assert (C:forallb (checked (cache cells pages) (cache inputs [9;10]%nat)) table=true)
    by (vm_compute;reflexivity).
  intro E. rewrite <- (restore pages [9;10]%nat).
  exact (proj1 (forallb_forall _ _) C _ E).
Qed.
End PtwDCachePort1.
