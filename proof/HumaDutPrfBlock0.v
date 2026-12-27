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
Module PrfBlock0.
Definition block0 := [
  Cell (L 255826 862 1094) (L 334409 196 405) (L 334408 195 40) (L 383204 9 340) (L 334407 193 41) (L 35106 91 69) (L 35105 190 559);
  Cell (L 255865 862 1133) (L 334406 196 406) (L 334405 195 41) (L 383203 9 339) (L 334404 193 42) (L 35181 91 71) (L 35179 190 560);
  Cell (L 255876 862 1144) (L 334400 196 407) (L 334399 195 42) (L 383202 9 338) (L 334398 193 43) (L 35255 91 73) (L 35254 190 561);
  Cell (L 255887 862 1155) (L 334397 196 408) (L 334396 195 43) (L 383201 9 337) (L 334395 193 44) (L 35330 91 75) (L 35329 190 562);
  Cell (L 255898 862 1166) (L 334393 196 409) (L 334392 195 44) (L 383200 9 336) (L 334391 193 45) (L 35405 91 77) (L 35404 190 563);
  Cell (L 255909 862 1177) (L 334390 196 410) (L 334389 195 45) (L 383199 9 335) (L 334388 193 46) (L 35480 91 79) (L 35479 190 564);
  Cell (L 255920 862 1188) (L 334387 196 411) (L 334386 195 46) (L 383198 9 334) (L 334385 193 47) (L 35556 91 81) (L 35555 190 565);
  Cell (L 255931 862 1199) (L 334384 196 412) (L 334382 195 47) (L 383197 9 333) (L 334381 193 48) (L 35631 91 83) (L 35630 190 566)].
Lemma checked0 : Forall PrfEdge.certified block0.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat split|]);constructor. Qed.
Definition block1 := [
  Cell (L 255942 862 1210) (L 334378 196 413) (L 334377 195 48) (L 383196 9 332) (L 334376 193 49) (L 35707 91 85) (L 35705 190 567);
  Cell (L 255953 862 1221) (L 334375 196 414) (L 334374 195 49) (L 383195 9 331) (L 334372 193 50) (L 35781 91 87) (L 35780 190 568);
  Cell (L 255837 862 1105) (L 334371 196 415) (L 334370 195 50) (L 383194 9 330) (L 334369 193 51) (L 35856 91 89) (L 35855 190 569);
  Cell (L 255848 862 1116) (L 334368 196 416) (L 334367 195 51) (L 383193 9 329) (L 334366 193 52) (L 35932 91 91) (L 35931 190 570);
  Cell (L 255857 862 1125) (L 334365 196 417) (L 334364 195 52) (L 383192 9 328) (L 334363 193 53) (L 36008 91 93) (L 36007 190 571);
  Cell (L 255858 862 1126) (L 334362 196 418) (L 334360 195 53) (L 383191 9 327) (L 334359 193 54) (L 36085 91 95) (L 36084 190 572);
  Cell (L 255859 862 1127) (L 334356 196 419) (L 334355 195 54) (L 383190 9 326) (L 334354 193 55) (L 36161 91 97) (L 36160 190 573);
  Cell (L 255860 862 1128) (L 334353 196 420) (L 334352 195 55) (L 383189 9 325) (L 334350 193 56) (L 36237 91 99) (L 36236 190 574)].
Lemma checked1 : Forall PrfEdge.certified block1.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat split|]);constructor. Qed.
Definition block2 := [
  Cell (L 255861 862 1129) (L 334349 196 421) (L 334348 195 56) (L 383188 9 324) (L 334347 193 57) (L 36314 91 101) (L 36313 190 575);
  Cell (L 255862 862 1130) (L 334346 196 422) (L 334345 195 57) (L 383187 9 323) (L 334344 193 58) (L 36392 91 103) (L 36389 190 576);
  Cell (L 255863 862 1131) (L 334343 196 423) (L 334342 195 58) (L 383186 9 322) (L 334341 193 59) (L 36468 92 1) (L 36466 190 577);
  Cell (L 255864 862 1132) (L 334340 196 424) (L 334339 195 59) (L 383185 9 321) (L 334338 193 60) (L 36544 92 3) (L 36542 190 578);
  Cell (L 255866 862 1134) (L 334335 196 425) (L 334334 195 60) (L 383183 9 319) (L 334333 193 61) (L 36619 92 5) (L 36618 190 579);
  Cell (L 255867 862 1135) (L 334306 196 426) (L 334305 195 61) (L 383181 9 317) (L 334304 193 62) (L 36695 92 7) (L 36693 190 580);
  Cell (L 255868 862 1136) (L 334302 196 427) (L 334301 195 62) (L 383180 9 316) (L 334300 193 63) (L 36770 92 9) (L 36769 190 581);
  Cell (L 255869 862 1137) (L 334299 196 428) (L 334298 195 63) (L 383179 9 315) (L 334297 193 64) (L 36845 92 11) (L 36844 190 582)].
Lemma checked2 : Forall PrfEdge.certified block2.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat split|]);constructor. Qed.
Definition block3 := [
  Cell (L 255870 862 1138) (L 334296 196 429) (L 334295 195 64) (L 383178 9 314) (L 334294 193 65) (L 36920 92 13) (L 36919 190 583);
  Cell (L 255871 862 1139) (L 334293 196 430) (L 334291 195 65) (L 383177 9 313) (L 334290 193 66) (L 36994 92 15) (L 36993 190 584);
  Cell (L 255872 862 1140) (L 334289 196 431) (L 334288 195 66) (L 383176 9 312) (L 334287 193 67) (L 37070 92 17) (L 37069 190 585);
  Cell (L 255873 862 1141) (L 334286 196 432) (L 334285 195 67) (L 383175 9 311) (L 334284 193 68) (L 37146 92 19) (L 37145 190 586);
  Cell (L 255874 862 1142) (L 334283 196 433) (L 334282 195 68) (L 383174 9 310) (L 334280 193 69) (L 37221 92 21) (L 37219 190 587);
  Cell (L 255875 862 1143) (L 334278 196 434) (L 334277 195 69) (L 383172 9 308) (L 334276 193 70) (L 37295 92 23) (L 37294 190 588);
  Cell (L 255877 862 1145) (L 334274 196 435) (L 334273 195 70) (L 383171 9 307) (L 334272 193 71) (L 37370 92 25) (L 37369 190 589);
  Cell (L 255878 862 1146) (L 334271 196 436) (L 334270 195 71) (L 383170 9 306) (L 334269 193 72) (L 37446 92 27) (L 37444 190 590)].
Lemma checked3 : Forall PrfEdge.certified block3.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat split|]);constructor. Qed.
Definition rows := ((block0 ++ block1) ++ (block2 ++ block3))%list.
Lemma checked : Forall PrfEdge.certified rows.
Proof. unfold rows. rewrite !Forall_app. exact (conj (conj checked0 checked1) (conj checked2 checked3)). Qed.
Lemma layout st : ReadBank.words st PrfBank.group0 = map (old st) rows.
Proof. reflexivity. Qed.
End PrfBlock0.
