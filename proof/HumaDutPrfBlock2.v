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
From Huma Require Import HumaDutPrfEdge.
Import PrfEdge.
Module PrfBlock2.
Definition block0 := [
  Cell (L 255914 862 1182) (L 334166 196 469) (L 334165 195 104) (L 383135 9 271) (L 334164 193 105) (L 39934 92 93) (L 39933 190 623);
  Cell (L 255915 862 1183) (L 334163 196 470) (L 334162 195 105) (L 383134 9 270) (L 334161 193 106) (L 40009 92 95) (L 40008 190 624);
  Cell (L 255916 862 1184) (L 334160 196 471) (L 334159 195 106) (L 383133 9 269) (L 334158 193 107) (L 40084 92 97) (L 40083 190 625);
  Cell (L 255917 862 1185) (L 334157 196 472) (L 334156 195 107) (L 383132 9 268) (L 334155 193 108) (L 40160 92 99) (L 40158 190 626);
  Cell (L 255918 862 1186) (L 334154 196 473) (L 334153 195 108) (L 383131 9 267) (L 334152 193 109) (L 40235 92 101) (L 40234 190 627);
  Cell (L 255919 862 1187) (L 334151 196 474) (L 334150 195 109) (L 383130 9 266) (L 334149 193 110) (L 40310 92 103) (L 40309 190 628);
  Cell (L 255921 862 1189) (L 334148 196 475) (L 334147 195 110) (L 383129 9 265) (L 334146 193 111) (L 40385 92 105) (L 40383 190 629);
  Cell (L 255922 862 1190) (L 334145 196 476) (L 334144 195 111) (L 383128 9 264) (L 334142 193 112) (L 40459 92 107) (L 40458 190 630)].
Lemma checked0 : Forall PrfEdge.certified block0.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat split|]);constructor. Qed.
Definition block1 := [
  Cell (L 255923 862 1191) (L 334141 196 477) (L 334140 195 112) (L 383127 9 263) (L 334139 193 113) (L 40535 92 109) (L 40534 190 631);
  Cell (L 255924 862 1192) (L 334138 196 478) (L 334137 195 113) (L 383126 9 262) (L 334136 193 114) (L 40611 92 111) (L 40610 190 632);
  Cell (L 255925 862 1193) (L 334135 196 479) (L 334134 195 114) (L 383125 9 261) (L 334133 193 115) (L 40685 92 113) (L 40684 190 633);
  Cell (L 255926 862 1194) (L 334132 196 480) (L 334131 195 115) (L 383124 9 260) (L 334130 193 116) (L 40760 92 115) (L 40759 190 634);
  Cell (L 255927 862 1195) (L 334129 196 481) (L 334128 195 116) (L 383123 9 259) (L 334127 193 117) (L 40835 92 117) (L 40834 190 635);
  Cell (L 255928 862 1196) (L 334126 196 482) (L 334125 195 117) (L 383122 9 258) (L 334124 193 118) (L 40911 92 119) (L 40909 190 636);
  Cell (L 255929 862 1197) (L 334123 196 483) (L 334122 195 118) (L 383121 9 257) (L 334121 193 119) (L 40988 92 121) (L 40986 190 637);
  Cell (L 255930 862 1198) (L 334120 196 484) (L 334119 195 119) (L 383120 9 256) (L 334118 193 120) (L 41064 93 0) (L 41062 190 638)].
Lemma checked1 : Forall PrfEdge.certified block1.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat split|]);constructor. Qed.
Definition block2 := [
  Cell (L 255932 862 1200) (L 334117 196 485) (L 334116 195 120) (L 383119 9 255) (L 334115 193 121) (L 41140 93 2) (L 41138 190 639);
  Cell (L 255933 862 1201) (L 334114 196 486) (L 334113 195 121) (L 383118 9 254) (L 334112 193 122) (L 41216 93 4) (L 41214 190 640);
  Cell (L 255934 862 1202) (L 334111 196 487) (L 334110 195 122) (L 383117 9 253) (L 334109 193 123) (L 41292 93 6) (L 41291 190 641);
  Cell (L 255935 862 1203) (L 334108 196 488) (L 334107 195 123) (L 383116 9 252) (L 334106 193 124) (L 41368 93 8) (L 41367 190 642);
  Cell (L 255936 862 1204) (L 334105 196 489) (L 334104 195 124) (L 383115 9 251) (L 334103 193 125) (L 41444 93 10) (L 41443 190 643);
  Cell (L 255937 862 1205) (L 334102 196 490) (L 334101 195 125) (L 383114 9 250) (L 334100 193 126) (L 41520 93 12) (L 41519 190 644);
  Cell (L 255938 862 1206) (L 334099 196 491) (L 334098 195 126) (L 383113 9 249) (L 334097 193 127) (L 41596 93 14) (L 41595 190 645);
  Cell (L 255939 862 1207) (L 334096 196 492) (L 334095 195 127) (L 383112 9 248) (L 334094 193 128) (L 41671 93 16) (L 41670 190 646)].
Lemma checked2 : Forall PrfEdge.certified block2.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat split|]);constructor. Qed.
Definition block3 := [
  Cell (L 255940 862 1208) (L 334093 196 493) (L 334092 195 128) (L 383111 9 247) (L 334091 193 129) (L 41747 93 18) (L 41746 190 647);
  Cell (L 255941 862 1209) (L 334090 196 494) (L 334089 195 129) (L 383110 9 246) (L 334088 193 130) (L 41823 93 20) (L 41821 190 648);
  Cell (L 255943 862 1211) (L 334087 196 495) (L 334086 195 130) (L 383109 9 245) (L 334085 193 131) (L 41897 93 22) (L 41896 190 649);
  Cell (L 255944 862 1212) (L 334084 196 496) (L 334083 195 131) (L 383108 9 244) (L 334082 193 132) (L 41972 93 24) (L 41971 190 650);
  Cell (L 255945 862 1213) (L 334081 196 497) (L 334080 195 132) (L 383107 9 243) (L 334079 193 133) (L 42047 93 26) (L 42046 190 651);
  Cell (L 255946 862 1214) (L 334078 196 498) (L 334077 195 133) (L 383106 9 242) (L 334076 193 134) (L 42122 93 28) (L 42121 190 652);
  Cell (L 255947 862 1215) (L 334075 196 499) (L 334074 195 134) (L 383105 9 241) (L 334073 193 135) (L 42198 93 30) (L 42197 190 653);
  Cell (L 255948 862 1216) (L 334072 196 500) (L 334071 195 135) (L 383104 9 240) (L 334070 193 136) (L 42273 93 32) (L 42272 190 654)].
Lemma checked3 : Forall PrfEdge.certified block3.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat split|]);constructor. Qed.
Definition rows := ((block0 ++ block1) ++ (block2 ++ block3))%list.
Lemma checked : Forall PrfEdge.certified rows.
Proof. unfold rows. rewrite !Forall_app. exact (conj (conj checked0 checked1) (conj checked2 checked3)). Qed.
Lemma layout st : ReadBank.words st PrfBank.group2 = map (old st) rows.
Proof. reflexivity. Qed.
End PrfBlock2.
