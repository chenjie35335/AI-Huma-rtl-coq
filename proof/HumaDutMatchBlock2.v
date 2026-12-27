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
Module MatchBlock2.
Definition block0 := [
  Cell (L 234325 847 1003) (L 276050 486 316) (L 276049 484 160) (L 366378 1 1774) (L 276048 483 96) (L 61009 481 938) (L 322219 475 292);
  Cell (L 234326 847 1004) (L 275657 486 348) (L 275656 484 192) (L 366305 1 1701) (L 275655 483 144) (L 64865 482 14) (L 322195 475 295);
  Cell (L 234327 847 1005) (L 275254 486 380) (L 275253 484 224) (L 366221 1 1617) (L 275252 483 192) (L 68786 482 30) (L 322171 475 298);
  Cell (L 234328 847 1006) (L 274878 486 412) (L 274877 484 256) (L 366145 1 1541) (L 274876 483 240) (L 72714 482 46) (L 322147 475 301);
  Cell (L 234329 847 1007) (L 274470 486 444) (L 274469 484 288) (L 366063 1 1459) (L 274468 483 288) (L 76571 482 62) (L 322123 475 304);
  Cell (L 234330 847 1008) (L 274071 486 476) (L 274070 484 320) (L 366000 1 1396) (L 274069 483 336) (L 80341 482 78) (L 322099 475 307);
  Cell (L 234332 847 1010) (L 273682 486 508) (L 273681 484 352) (L 365923 1 1319) (L 273680 483 384) (L 84242 482 94) (L 322074 475 310);
  Cell (L 234333 847 1011) (L 360054 486 541) (L 360053 484 385) (L 394983 14 810) (L 360052 483 433) (L 88143 482 110) (L 322050 475 313)].
Lemma checked0 : Forall MatchWrite.certified block0.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Definition block1 := [
  Cell (L 234334 847 1012) (L 276015 486 318) (L 276014 484 162) (L 366372 1 1768) (L 276013 483 99) (L 61253 481 939) (L 322219 475 292);
  Cell (L 234335 847 1013) (L 275625 486 350) (L 275624 484 194) (L 366300 1 1696) (L 275623 483 147) (L 65104 482 15) (L 322195 475 295);
  Cell (L 234336 847 1014) (L 275251 486 382) (L 275250 484 226) (L 366220 1 1616) (L 275249 483 195) (L 69033 482 31) (L 322171 475 298);
  Cell (L 234337 847 1015) (L 274837 486 414) (L 274836 484 258) (L 366136 1 1532) (L 274835 483 243) (L 72952 482 47) (L 322147 475 301);
  Cell (L 234338 847 1016) (L 274439 486 446) (L 274438 484 290) (L 366059 1 1455) (L 274437 483 291) (L 76802 482 63) (L 322123 475 304);
  Cell (L 234339 847 1017) (L 274068 486 478) (L 274067 484 322) (L 365999 1 1395) (L 274066 483 339) (L 80583 482 79) (L 322099 475 307);
  Cell (L 234340 847 1018) (L 273644 486 510) (L 273642 484 354) (L 365917 1 1313) (L 273641 483 387) (L 84487 482 95) (L 322074 475 310);
  Cell (L 234341 847 1019) (L 360022 486 543) (L 360021 484 387) (L 394978 14 805) (L 360020 483 436) (L 88387 482 111) (L 322050 475 313)].
Lemma checked1 : Forall MatchWrite.certified block1.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Definition block2 := [
  Cell (L 234343 847 1021) (L 275985 486 320) (L 275984 484 164) (L 366369 1 1765) (L 275983 483 102) (L 61493 482 0) (L 322219 475 292);
  Cell (L 234344 847 1022) (L 275622 486 352) (L 275621 484 196) (L 366299 1 1695) (L 275620 483 150) (L 65344 482 16) (L 322195 475 295);
  Cell (L 234345 847 1023) (L 275212 486 384) (L 275211 484 228) (L 366210 1 1606) (L 275210 483 198) (L 69279 482 32) (L 322171 475 298);
  Cell (L 234346 847 1024) (L 274807 486 416) (L 274805 484 260) (L 366132 1 1528) (L 274804 483 246) (L 73197 482 48) (L 322147 475 301);
  Cell (L 234347 847 1025) (L 274436 486 448) (L 274435 484 292) (L 366058 1 1454) (L 274434 483 294) (L 77037 482 64) (L 322123 475 304);
  Cell (L 234348 847 1026) (L 274029 486 480) (L 274028 484 324) (L 365993 1 1389) (L 274027 483 342) (L 80824 482 80) (L 322099 475 307);
  Cell (L 234349 847 1027) (L 273612 486 512) (L 273611 484 356) (L 365914 1 1310) (L 273610 483 390) (L 84729 482 96) (L 322074 475 310);
  Cell (L 234350 847 1028) (L 360019 486 545) (L 360018 484 389) (L 394977 14 804) (L 360016 483 439) (L 88630 482 112) (L 322050 475 313)].
Lemma checked2 : Forall MatchWrite.certified block2.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Definition block3 := [
  Cell (L 234351 847 1029) (L 275982 486 322) (L 275981 484 166) (L 366368 1 1764) (L 275980 483 105) (L 61732 482 1) (L 322219 475 292);
  Cell (L 234352 847 1030) (L 275586 486 354) (L 275585 484 198) (L 366292 1 1688) (L 275584 483 153) (L 65583 482 17) (L 322195 475 295);
  Cell (L 234354 847 1032) (L 275179 486 386) (L 275178 484 230) (L 366204 1 1600) (L 275177 483 201) (L 69523 482 33) (L 322171 475 298);
  Cell (L 234355 847 1033) (L 274803 486 418) (L 274802 484 262) (L 366131 1 1527) (L 274801 483 249) (L 73438 482 49) (L 322147 475 301);
  Cell (L 234356 847 1034) (L 274399 486 450) (L 274398 484 294) (L 366051 1 1447) (L 274397 483 297) (L 77271 482 65) (L 322123 475 304);
  Cell (L 234357 847 1035) (L 273994 486 482) (L 273993 484 326) (L 365989 1 1385) (L 273992 483 345) (L 81065 482 81) (L 322099 475 307);
  Cell (L 234358 847 1036) (L 273609 486 514) (L 273608 484 358) (L 365913 1 1309) (L 273607 483 393) (L 84974 482 97) (L 322074 475 310);
  Cell (L 234359 847 1037) (L 359975 486 547) (L 359974 484 391) (L 394970 14 797) (L 359973 483 442) (L 88873 482 113) (L 322050 475 313)].
Lemma checked3 : Forall MatchWrite.certified block3.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Definition rows := ((block0 ++ block1) ++ (block2 ++ block3))%list.
Lemma checked : Forall MatchWrite.certified rows.
Proof. unfold rows. rewrite !Forall_app. exact (conj (conj checked0 checked1) (conj checked2 checked3)). Qed.
Lemma layout st : ReadBank.words st MatchBank.g2 = map (old st) rows.
Proof. reflexivity. Qed.
End MatchBlock2.
