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
Module PrfBlock1.
Definition block0 := [
  Cell (L 255879 862 1147) (L 334268 196 437) (L 334267 195 72) (L 383169 9 305) (L 334266 193 73) (L 37521 92 29) (L 37520 190 591);
  Cell (L 255880 862 1148) (L 334265 196 438) (L 334263 195 73) (L 383168 9 304) (L 334262 193 74) (L 37596 92 31) (L 37595 190 592);
  Cell (L 255881 862 1149) (L 334261 196 439) (L 334259 195 74) (L 383167 9 303) (L 334258 193 75) (L 37671 92 33) (L 37670 190 593);
  Cell (L 255882 862 1150) (L 334257 196 440) (L 334255 195 75) (L 383166 9 302) (L 334254 193 76) (L 37745 92 35) (L 37744 190 594);
  Cell (L 255883 862 1151) (L 334253 196 441) (L 334252 195 76) (L 383165 9 301) (L 334251 193 77) (L 37821 92 37) (L 37820 190 595);
  Cell (L 255884 862 1152) (L 334250 196 442) (L 334249 195 77) (L 383164 9 300) (L 334247 193 78) (L 37897 92 39) (L 37896 190 596);
  Cell (L 255885 862 1153) (L 334246 196 443) (L 334245 195 78) (L 383162 9 298) (L 334244 193 79) (L 37972 92 41) (L 37970 190 597);
  Cell (L 255886 862 1154) (L 334243 196 444) (L 334242 195 79) (L 383161 9 297) (L 334241 193 80) (L 38046 92 43) (L 38045 190 598)].
Lemma checked0 : Forall PrfEdge.certified block0.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat split|]);constructor. Qed.
Definition block1 := [
  Cell (L 255888 862 1156) (L 334240 196 445) (L 334239 195 80) (L 383160 9 296) (L 334238 193 81) (L 38121 92 45) (L 38120 190 599);
  Cell (L 255889 862 1157) (L 334237 196 446) (L 334236 195 81) (L 383159 9 295) (L 334235 193 82) (L 38196 92 47) (L 38194 190 600);
  Cell (L 255890 862 1158) (L 334234 196 447) (L 334233 195 82) (L 383158 9 294) (L 334232 193 83) (L 38270 92 49) (L 38269 190 601);
  Cell (L 255891 862 1159) (L 334231 196 448) (L 334230 195 83) (L 383157 9 293) (L 334229 193 84) (L 38345 92 51) (L 38344 190 602);
  Cell (L 255892 862 1160) (L 334228 196 449) (L 334227 195 84) (L 383156 9 292) (L 334226 193 85) (L 38420 92 53) (L 38419 190 603);
  Cell (L 255893 862 1161) (L 334225 196 450) (L 334224 195 85) (L 383155 9 291) (L 334223 193 86) (L 38496 92 55) (L 38495 190 604);
  Cell (L 255894 862 1162) (L 334222 196 451) (L 334221 195 86) (L 383154 9 290) (L 334220 193 87) (L 38573 92 57) (L 38572 190 605);
  Cell (L 255895 862 1163) (L 334219 196 452) (L 334218 195 87) (L 383153 9 289) (L 334217 193 88) (L 38650 92 59) (L 38649 190 606)].
Lemma checked1 : Forall PrfEdge.certified block1.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat split|]);constructor. Qed.
Definition block2 := [
  Cell (L 255896 862 1164) (L 334215 196 453) (L 334214 195 88) (L 383152 9 288) (L 334213 193 89) (L 38727 92 61) (L 38726 190 607);
  Cell (L 255897 862 1165) (L 334212 196 454) (L 334210 195 89) (L 383150 9 286) (L 334209 193 90) (L 38803 92 63) (L 38802 190 608);
  Cell (L 255899 862 1167) (L 334208 196 455) (L 334207 195 90) (L 383149 9 285) (L 334206 193 91) (L 38879 92 65) (L 38878 190 609);
  Cell (L 255900 862 1168) (L 334205 196 456) (L 334204 195 91) (L 383148 9 284) (L 334203 193 92) (L 38955 92 67) (L 38954 190 610);
  Cell (L 255901 862 1169) (L 334202 196 457) (L 334201 195 92) (L 383147 9 283) (L 334200 193 93) (L 39032 92 69) (L 39031 190 611);
  Cell (L 255902 862 1170) (L 334199 196 458) (L 334198 195 93) (L 383146 9 282) (L 334197 193 94) (L 39109 92 71) (L 39108 190 612);
  Cell (L 255903 862 1171) (L 334196 196 459) (L 334195 195 94) (L 383145 9 281) (L 334194 193 95) (L 39183 92 73) (L 39182 190 613);
  Cell (L 255904 862 1172) (L 334193 196 460) (L 334192 195 95) (L 383144 9 280) (L 334191 193 96) (L 39258 92 75) (L 39257 190 614)].
Lemma checked2 : Forall PrfEdge.certified block2.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat split|]);constructor. Qed.
Definition block3 := [
  Cell (L 255905 862 1173) (L 334190 196 461) (L 334189 195 96) (L 383143 9 279) (L 334188 193 97) (L 39333 92 77) (L 39332 190 615);
  Cell (L 255906 862 1174) (L 334187 196 462) (L 334186 195 97) (L 383142 9 278) (L 334185 193 98) (L 39409 92 79) (L 39407 190 616);
  Cell (L 255907 862 1175) (L 334184 196 463) (L 334183 195 98) (L 383141 9 277) (L 334182 193 99) (L 39484 92 81) (L 39483 190 617);
  Cell (L 255908 862 1176) (L 334181 196 464) (L 334180 195 99) (L 383140 9 276) (L 334179 193 100) (L 39559 92 83) (L 39558 190 618);
  Cell (L 255910 862 1178) (L 334178 196 465) (L 334177 195 100) (L 383139 9 275) (L 334176 193 101) (L 39634 92 85) (L 39632 190 619);
  Cell (L 255911 862 1179) (L 334175 196 466) (L 334174 195 101) (L 383138 9 274) (L 334173 193 102) (L 39708 92 87) (L 39707 190 620);
  Cell (L 255912 862 1180) (L 334172 196 467) (L 334171 195 102) (L 383137 9 273) (L 334170 193 103) (L 39784 92 89) (L 39783 190 621);
  Cell (L 255913 862 1181) (L 334169 196 468) (L 334168 195 103) (L 383136 9 272) (L 334167 193 104) (L 39860 92 91) (L 39859 190 622)].
Lemma checked3 : Forall PrfEdge.certified block3.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat split|]);constructor. Qed.
Definition rows := ((block0 ++ block1) ++ (block2 ++ block3))%list.
Lemma checked : Forall PrfEdge.certified rows.
Proof. unfold rows. rewrite !Forall_app. exact (conj (conj checked0 checked1) (conj checked2 checked3)). Qed.
Lemma layout st : ReadBank.words st PrfBank.group1 = map (old st) rows.
Proof. reflexivity. Qed.
End PrfBlock1.
