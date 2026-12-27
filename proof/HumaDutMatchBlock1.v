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
Module MatchBlock1.
Definition block0 := [
  Cell (L 234290 847 968) (L 276121 486 308) (L 276120 484 152) (L 366390 1 1786) (L 276119 483 84) (L 60045 481 934) (L 322219 475 292);
  Cell (L 234291 847 969) (L 275770 486 340) (L 275769 484 184) (L 366329 1 1725) (L 275768 483 132) (L 63897 482 10) (L 322195 475 295);
  Cell (L 234292 847 970) (L 275359 486 372) (L 275357 484 216) (L 366240 1 1636) (L 275356 483 180) (L 67804 482 26) (L 322171 475 298);
  Cell (L 234293 847 971) (L 274954 486 404) (L 274953 484 248) (L 366159 1 1555) (L 274952 483 228) (L 71736 482 42) (L 322147 475 301);
  Cell (L 234294 847 972) (L 274582 486 436) (L 274581 484 280) (L 366087 1 1483) (L 274580 483 276) (L 75608 482 58) (L 322123 475 304);
  Cell (L 234295 847 973) (L 274177 486 468) (L 274176 484 312) (L 366015 1 1411) (L 274175 483 324) (L 79371 482 74) (L 322099 475 307);
  Cell (L 234296 847 974) (L 273763 486 500) (L 273761 484 344) (L 365940 1 1336) (L 273760 483 372) (L 83256 482 90) (L 322074 475 310);
  Cell (L 234297 847 975) (L 360166 486 533) (L 360165 484 377) (L 395007 14 834) (L 360164 483 421) (L 87167 482 106) (L 322050 475 313)].
Lemma checked0 : Forall MatchWrite.certified block0.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Definition block1 := [
  Cell (L 234299 847 977) (L 276118 486 310) (L 276117 484 154) (L 366389 1 1785) (L 276116 483 87) (L 60284 481 935) (L 322219 475 292);
  Cell (L 234300 847 978) (L 275734 486 342) (L 275733 484 186) (L 366322 1 1718) (L 275732 483 135) (L 64140 482 11) (L 322195 475 295);
  Cell (L 234301 847 979) (L 275325 486 374) (L 275324 484 218) (L 366234 1 1630) (L 275323 483 183) (L 68050 482 27) (L 322171 475 298);
  Cell (L 234302 847 980) (L 274951 486 406) (L 274950 484 250) (L 366158 1 1554) (L 274948 483 231) (L 71982 482 43) (L 322147 475 301);
  Cell (L 234303 847 981) (L 274545 486 438) (L 274542 484 282) (L 366078 1 1474) (L 274541 483 279) (L 75852 482 59) (L 322123 475 304);
  Cell (L 234304 847 982) (L 274146 486 470) (L 274145 484 314) (L 366012 1 1408) (L 274144 483 327) (L 79614 482 75) (L 322099 475 307);
  Cell (L 234305 847 983) (L 273759 486 502) (L 273758 484 346) (L 365939 1 1335) (L 273757 483 375) (L 83501 482 91) (L 322074 475 310);
  Cell (L 234306 847 984) (L 360128 486 535) (L 360127 484 379) (L 394999 14 826) (L 360126 483 424) (L 87411 482 107) (L 322050 475 313)].
Lemma checked1 : Forall MatchWrite.certified block1.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Definition block2 := [
  Cell (L 234307 847 985) (L 276083 486 312) (L 276082 484 156) (L 366383 1 1779) (L 276081 483 90) (L 60524 481 936) (L 322219 475 292);
  Cell (L 234308 847 986) (L 275701 486 344) (L 275700 484 188) (L 366316 1 1712) (L 275699 483 138) (L 64386 482 12) (L 322195 475 295);
  Cell (L 234310 847 988) (L 275322 486 376) (L 275321 484 220) (L 366233 1 1629) (L 275319 483 186) (L 68296 482 28) (L 322171 475 298);
  Cell (L 234311 847 989) (L 274913 486 408) (L 274912 484 252) (L 366151 1 1547) (L 274911 483 234) (L 72228 482 44) (L 322147 475 301);
  Cell (L 234312 847 990) (L 274512 486 440) (L 274510 484 284) (L 366072 1 1468) (L 274509 483 282) (L 76098 482 60) (L 322123 475 304);
  Cell (L 234313 847 991) (L 274143 486 472) (L 274142 484 316) (L 366011 1 1407) (L 274141 483 330) (L 79858 482 76) (L 322099 475 307);
  Cell (L 234314 847 992) (L 273719 486 504) (L 273718 484 348) (L 365930 1 1326) (L 273716 483 378) (L 83746 482 92) (L 322074 475 310);
  Cell (L 234315 847 993) (L 360096 486 537) (L 360095 484 381) (L 394994 14 821) (L 360094 483 427) (L 87656 482 108) (L 322050 475 313)].
Lemma checked2 : Forall MatchWrite.certified block2.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Definition block3 := [
  Cell (L 234316 847 994) (L 276053 486 314) (L 276052 484 158) (L 366379 1 1775) (L 276051 483 93) (L 60762 481 937) (L 322219 475 292);
  Cell (L 234317 847 995) (L 275698 486 346) (L 275697 484 190) (L 366315 1 1711) (L 275695 483 141) (L 64627 482 13) (L 322195 475 295);
  Cell (L 234318 847 996) (L 275283 486 378) (L 275282 484 222) (L 366224 1 1620) (L 275281 483 189) (L 68542 482 29) (L 322171 475 298);
  Cell (L 234319 847 997) (L 274882 486 410) (L 274880 484 254) (L 366146 1 1542) (L 274879 483 237) (L 72474 482 45) (L 322147 475 301);
  Cell (L 234321 847 999) (L 274508 486 442) (L 274507 484 286) (L 366071 1 1467) (L 274506 483 285) (L 76331 482 61) (L 322123 475 304);
  Cell (L 234322 847 1000) (L 274103 486 474) (L 274102 484 318) (L 366003 1 1399) (L 274101 483 333) (L 80099 482 77) (L 322099 475 307);
  Cell (L 234323 847 1001) (L 273686 486 506) (L 273685 484 350) (L 365924 1 1320) (L 273684 483 381) (L 83999 482 93) (L 322074 475 310);
  Cell (L 234324 847 1002) (L 360093 486 539) (L 360092 484 383) (L 394993 14 820) (L 360091 483 430) (L 87899 482 109) (L 322050 475 313)].
Lemma checked3 : Forall MatchWrite.certified block3.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Definition rows := ((block0 ++ block1) ++ (block2 ++ block3))%list.
Lemma checked : Forall MatchWrite.certified rows.
Proof. unfold rows. rewrite !Forall_app. exact (conj (conj checked0 checked1) (conj checked2 checked3)). Qed.
Lemma layout st : ReadBank.words st MatchBank.g1 = map (old st) rows.
Proof. reflexivity. Qed.
End MatchBlock1.
