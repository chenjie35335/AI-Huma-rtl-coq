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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchBank HumaDutMatchWrite.
Import MatchWrite.
Module MatchBlock0.
Definition block0 := [
  Cell (L 234237 847 915) (L 276353 486 300) (L 276352 484 144) (L 366414 1 1810) (L 276350 483 72) (L 59074 481 930) (L 322219 475 292);
  Cell (L 234276 847 954) (L 275846 486 332) (L 275845 484 176) (L 366345 1 1741) (L 275844 483 120) (L 62940 482 6) (L 322195 475 295);
  Cell (L 234287 847 965) (L 275471 486 364) (L 275470 484 208) (L 366265 1 1661) (L 275469 483 168) (L 66819 482 22) (L 322171 475 298);
  Cell (L 234298 847 976) (L 275061 486 396) (L 275060 484 240) (L 366176 1 1572) (L 275059 483 216) (L 70752 482 38) (L 322147 475 301);
  Cell (L 234309 847 987) (L 274658 486 428) (L 274657 484 272) (L 366103 1 1499) (L 274656 483 264) (L 74651 482 54) (L 322123 475 304);
  Cell (L 234320 847 998) (L 274291 486 460) (L 274290 484 304) (L 366035 1 1431) (L 274289 483 312) (L 78436 482 70) (L 322099 475 307);
  Cell (L 234331 847 1009) (L 273873 486 492) (L 273872 484 336) (L 365964 1 1360) (L 273871 483 360) (L 82282 482 86) (L 322074 475 310);
  Cell (L 234342 847 1020) (L 273433 486 524) (L 273432 484 368) (L 365888 1 1284) (L 273431 483 408) (L 86193 482 102) (L 322050 475 313)].
Lemma checked0 : Forall MatchWrite.certified block0.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Definition block1 := [
  Cell (L 234353 847 1031) (L 276290 486 302) (L 276289 484 146) (L 366408 1 1804) (L 276288 483 75) (L 59320 481 931) (L 322219 475 292);
  Cell (L 234364 847 1042) (L 275843 486 334) (L 275842 484 178) (L 366344 1 1740) (L 275841 483 123) (L 63179 482 7) (L 322195 475 295);
  Cell (L 234248 847 926) (L 275436 486 366) (L 275435 484 210) (L 366259 1 1655) (L 275434 483 171) (L 67066 482 23) (L 322171 475 298);
  Cell (L 234259 847 937) (L 275031 486 398) (L 275030 484 242) (L 366173 1 1569) (L 275029 483 219) (L 70998 482 39) (L 322147 475 301);
  Cell (L 234268 847 946) (L 274655 486 430) (L 274654 484 274) (L 366102 1 1498) (L 274653 483 267) (L 74888 482 55) (L 322123 475 304);
  Cell (L 234269 847 947) (L 274251 486 462) (L 274250 484 306) (L 366027 1 1423) (L 274249 483 315) (L 78667 482 71) (L 322099 475 307);
  Cell (L 234270 847 948) (L 273839 486 494) (L 273838 484 338) (L 365957 1 1353) (L 273837 483 363) (L 82523 482 87) (L 322074 475 310);
  Cell (L 234271 847 949) (L 273430 486 526) (L 273429 484 370) (L 365887 1 1283) (L 273428 483 411) (L 86437 482 103) (L 322050 475 313)].
Lemma checked1 : Forall MatchWrite.certified block1.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Definition block2 := [
  Cell (L 234272 847 950) (L 276254 486 304) (L 276253 484 148) (L 366405 1 1801) (L 276252 483 78) (L 59566 481 932) (L 322219 475 292);
  Cell (L 234273 847 951) (L 275806 486 336) (L 275805 484 180) (L 366336 1 1732) (L 275803 483 126) (L 63418 482 8) (L 322195 475 295);
  Cell (L 234274 847 952) (L 275402 486 368) (L 275401 484 212) (L 366252 1 1648) (L 275400 483 174) (L 67312 482 24) (L 322171 475 298);
  Cell (L 234275 847 953) (L 275027 486 400) (L 275026 484 244) (L 366172 1 1568) (L 275025 483 222) (L 71244 482 40) (L 322147 475 301);
  Cell (L 234277 847 955) (L 274617 486 432) (L 274615 484 276) (L 366092 1 1488) (L 274614 483 270) (L 75129 482 56) (L 322123 475 304);
  Cell (L 234278 847 956) (L 274220 486 464) (L 274219 484 308) (L 366024 1 1420) (L 274218 483 318) (L 78902 482 72) (L 322099 475 307);
  Cell (L 234279 847 957) (L 273836 486 496) (L 273835 484 340) (L 365956 1 1352) (L 273834 483 366) (L 82767 482 88) (L 322074 475 310);
  Cell (L 234280 847 958) (L 360201 486 529) (L 360200 484 373) (L 395014 14 841) (L 360199 483 415) (L 86679 482 104) (L 322050 475 313)].
Lemma checked2 : Forall MatchWrite.certified block2.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Definition block3 := [
  Cell (L 234281 847 959) (L 276185 486 306) (L 276184 484 150) (L 366396 1 1792) (L 276183 483 81) (L 59806 481 933) (L 322219 475 292);
  Cell (L 234282 847 960) (L 275773 486 338) (L 275772 484 182) (L 366330 1 1726) (L 275771 483 129) (L 63658 482 9) (L 322195 475 295);
  Cell (L 234283 847 961) (L 275399 486 370) (L 275398 484 214) (L 366251 1 1647) (L 275397 483 177) (L 67558 482 25) (L 322171 475 298);
  Cell (L 234284 847 962) (L 274987 486 402) (L 274986 484 246) (L 366164 1 1560) (L 274985 483 225) (L 71490 482 41) (L 322147 475 301);
  Cell (L 234285 847 963) (L 274585 486 434) (L 274584 484 278) (L 366088 1 1484) (L 274583 483 273) (L 75369 482 57) (L 322123 475 304);
  Cell (L 234286 847 964) (L 274217 486 466) (L 274216 484 310) (L 366023 1 1419) (L 274215 483 321) (L 79136 482 73) (L 322099 475 307);
  Cell (L 234288 847 966) (L 273797 486 498) (L 273796 484 342) (L 365947 1 1343) (L 273795 483 369) (L 83012 482 89) (L 322074 475 310);
  Cell (L 234289 847 967) (L 360169 486 531) (L 360168 484 375) (L 395008 14 835) (L 360167 483 418) (L 86923 482 105) (L 322050 475 313)].
Lemma checked3 : Forall MatchWrite.certified block3.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Definition rows := ((block0 ++ block1) ++ (block2 ++ block3))%list.
Lemma checked : Forall MatchWrite.certified rows.
Proof. unfold rows. rewrite !Forall_app. exact (conj (conj checked0 checked1) (conj checked2 checked3)). Qed.
Lemma layout st : ReadBank.words st MatchBank.g0 = map (old st) rows.
Proof. reflexivity. Qed.
End MatchBlock0.
