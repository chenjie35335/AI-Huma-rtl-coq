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
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutMatchPipe HumaDutMatchRename HumaDutMatchDecode
  HumaDutMatchFtqLogic HumaDutLoadCore HumaDutMatchLatch HumaDutMatchDispatch HumaDutStqWrite.
Import MatchTree MatchExtract MatchPipe LoadLogic.
From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchReplay.
Import MatchDecodeBus MatchReplay.
From Huma Require Import HumaDutMatchPipeEdge HumaDutStq HumaDutExLoadBits HumaDutStqFastTypeQBMatrix HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBDispatch.
From Huma Require Import HumaDutStqFastTypeQBStage .
From Huma Require Import HumaDutStqFastTypeQBTransfer .
From Huma Require Import HumaDutStqFastTypeQBStageBits .
From Huma Require Import HumaDutStqFastTypeQBEdge HumaDutStqFastTypeQBTrace.
From Huma Require Import HumaDutStqFastTypeQBTime .
From Huma Require Import HumaDutStqFastTypeQBPrefix HumaDutReadRoute.
From Huma Require Import HumaDutStqFastTypeQBPack .
From Huma Require Import HumaDutStqFastTypeQBNow .
From Huma Require Import HumaDutStqFastTypeQBNowEdge HumaDutReclaim HumaDutStqFastTypeQBOrigin.
From Huma Require Import HumaDutStqFastTypeQBFire .
From Huma Require Import HumaDutStqFastTypeQBUnion HumaDutWbRobMask HumaDutStqFastTypeQIdCert.
From Huma Require Import HumaDutStqFastTypeQBGrantTree .
Module StqFastTypeQBGrantPins.
Import ExLoadBits StqFastTypeQBPack StqFastTypeQBPrefix StqFastTypeQBGrantTree.
Definition branches i:=nth i [(ReadZero.L 135208 508 797);(ReadZero.L 137696 509 2);(ReadZero.L 140221 509 11);(ReadZero.L 142739 509 20);(ReadZero.L 145289 509 29);(ReadZero.L 147814 509 38);(ReadZero.L 150308 509 47);(ReadZero.L 152803 509 56)] (ReadZero.L 0 0 0).
Definition preds i:=nth i [(ReadZero.L 135206 506 163);(ReadZero.L 137695 506 187);(ReadZero.L 140213 506 211);(ReadZero.L 142731 506 235);(ReadZero.L 145287 506 259);(ReadZero.L 147810 507 11);(ReadZero.L 150307 507 35);(ReadZero.L 152798 507 59)] (ReadZero.L 0 0 0).
Definition path i:=nth i [
 (Join (ReadZero.L 153530 527 33) (Join (ReadZero.L 153524 525 169) (Join (ReadZero.L 153505 524 253) (Join (ReadZero.L 153502 523 19) (Join (ReadZero.L 153495 521 157) (Join (ReadZero.L 153491 519 34) (Join (ReadZero.L 153484 517 208) (Gate (ReadZero.L 153477 513 168) (ReadZero.L 153015 96 76) (ReadZero.L 153325 511 87) (ReadZero.L 153316 123 517))
  (Gate (ReadZero.L 153478 513 169) (ReadZero.L 153066 122 164) (ReadZero.L 153344 511 88) (ReadZero.L 153337 123 518)))
  (Gate (ReadZero.L 153489 513 170) (ReadZero.L 153088 156 296) (ReadZero.L 153370 511 89) (ReadZero.L 153361 123 519)))
  (Gate (ReadZero.L 153492 513 171) (ReadZero.L 153103 167 95) (ReadZero.L 153399 511 90) (ReadZero.L 153390 123 520)))
  (Gate (ReadZero.L 153498 513 172) (ReadZero.L 153139 197 64) (ReadZero.L 153406 511 91) (ReadZero.L 153404 123 521)))
  (Gate (ReadZero.L 153503 513 173) (ReadZero.L 153147 247 386) (ReadZero.L 153431 511 92) (ReadZero.L 153421 123 522)))
  (Gate (ReadZero.L 153514 513 174) (ReadZero.L 153172 268 157) (ReadZero.L 153455 511 93) (ReadZero.L 153446 123 523)))
  (Gate (ReadZero.L 153529 513 175) (ReadZero.L 153204 278 708) (ReadZero.L 153467 511 94) (ReadZero.L 153466 123 524)));
 (Join (ReadZero.L 154196 570 60) (Join (ReadZero.L 154176 567 977) (Join (ReadZero.L 154156 564 688) (Join (ReadZero.L 154143 543 778) (Join (ReadZero.L 154128 540 460) (Join (ReadZero.L 154118 539 298) (Join (ReadZero.L 154102 537 55) (Gate (ReadZero.L 154093 534 67) (ReadZero.L 153015 96 76) (ReadZero.L 153965 531 530) (ReadZero.L 153961 527 34))
  (Gate (ReadZero.L 154098 534 68) (ReadZero.L 153066 122 164) (ReadZero.L 153979 531 531) (ReadZero.L 153975 527 35)))
  (Gate (ReadZero.L 154111 534 69) (ReadZero.L 153088 156 296) (ReadZero.L 153992 531 532) (ReadZero.L 153988 527 36)))
  (Gate (ReadZero.L 154122 534 70) (ReadZero.L 153103 167 95) (ReadZero.L 154012 531 533) (ReadZero.L 154002 527 37)))
  (Gate (ReadZero.L 154136 534 71) (ReadZero.L 153139 197 64) (ReadZero.L 154036 531 534) (ReadZero.L 154029 527 38)))
  (Gate (ReadZero.L 154152 534 72) (ReadZero.L 153147 247 386) (ReadZero.L 154054 531 535) (ReadZero.L 154048 527 39)))
  (Gate (ReadZero.L 154167 534 73) (ReadZero.L 153172 268 157) (ReadZero.L 154067 531 536) (ReadZero.L 154061 527 40)))
  (Gate (ReadZero.L 154186 534 74) (ReadZero.L 153204 278 708) (ReadZero.L 154075 531 537) (ReadZero.L 154071 527 41)));
 (Join (ReadZero.L 154813 570 61) (Join (ReadZero.L 154805 567 978) (Join (ReadZero.L 154795 564 689) (Join (ReadZero.L 154785 543 779) (Join (ReadZero.L 154778 540 461) (Join (ReadZero.L 154767 539 299) (Join (ReadZero.L 154756 537 56) (Gate (ReadZero.L 154754 534 75) (ReadZero.L 153015 96 76) (ReadZero.L 154685 531 538) (ReadZero.L 154676 527 42))
  (Gate (ReadZero.L 154755 534 76) (ReadZero.L 153066 122 164) (ReadZero.L 154688 531 539) (ReadZero.L 154687 527 43)))
  (Gate (ReadZero.L 154763 534 77) (ReadZero.L 153088 156 296) (ReadZero.L 154700 531 540) (ReadZero.L 154699 527 44)))
  (Gate (ReadZero.L 154770 534 78) (ReadZero.L 153103 167 95) (ReadZero.L 154707 531 541) (ReadZero.L 154704 527 45)))
  (Gate (ReadZero.L 154782 534 79) (ReadZero.L 153139 197 64) (ReadZero.L 154712 531 542) (ReadZero.L 154710 527 46)))
  (Gate (ReadZero.L 154792 534 80) (ReadZero.L 153147 247 386) (ReadZero.L 154736 531 543) (ReadZero.L 154730 527 47)))
  (Gate (ReadZero.L 154800 534 81) (ReadZero.L 153172 268 157) (ReadZero.L 154747 531 544) (ReadZero.L 154741 527 48)))
  (Gate (ReadZero.L 154808 534 82) (ReadZero.L 153204 278 708) (ReadZero.L 154753 531 545) (ReadZero.L 154752 527 49)));
 (Join (ReadZero.L 155565 570 62) (Join (ReadZero.L 155563 567 979) (Join (ReadZero.L 155552 564 690) (Join (ReadZero.L 155549 543 780) (Join (ReadZero.L 155540 540 462) (Join (ReadZero.L 155536 539 300) (Join (ReadZero.L 155528 537 57) (Gate (ReadZero.L 155504 534 83) (ReadZero.L 153015 96 76) (ReadZero.L 155329 531 546) (ReadZero.L 155320 527 50))
  (Gate (ReadZero.L 155520 534 84) (ReadZero.L 153066 122 164) (ReadZero.L 155344 531 547) (ReadZero.L 155336 527 51)))
  (Gate (ReadZero.L 155535 534 85) (ReadZero.L 153088 156 296) (ReadZero.L 155365 531 548) (ReadZero.L 155359 527 52)))
  (Gate (ReadZero.L 155537 534 86) (ReadZero.L 153103 167 95) (ReadZero.L 155392 531 549) (ReadZero.L 155382 527 53)))
  (Gate (ReadZero.L 155547 534 87) (ReadZero.L 153139 197 64) (ReadZero.L 155413 531 550) (ReadZero.L 155409 527 54)))
  (Gate (ReadZero.L 155550 534 88) (ReadZero.L 153147 247 386) (ReadZero.L 155443 531 551) (ReadZero.L 155433 527 55)))
  (Gate (ReadZero.L 155560 534 89) (ReadZero.L 153172 268 157) (ReadZero.L 155471 531 552) (ReadZero.L 155463 527 56)))
  (Gate (ReadZero.L 155564 534 90) (ReadZero.L 153204 278 708) (ReadZero.L 155479 531 553) (ReadZero.L 155473 527 57)));
 (Join (ReadZero.L 156159 570 63) (Join (ReadZero.L 156151 567 980) (Join (ReadZero.L 156144 564 691) (Join (ReadZero.L 156142 543 781) (Join (ReadZero.L 156139 540 463) (Join (ReadZero.L 156136 539 301) (Join (ReadZero.L 156132 537 58) (Gate (ReadZero.L 156128 534 91) (ReadZero.L 153015 96 76) (ReadZero.L 155986 531 554) (ReadZero.L 155978 527 58))
  (Gate (ReadZero.L 156131 534 92) (ReadZero.L 153066 122 164) (ReadZero.L 156002 531 555) (ReadZero.L 155994 527 59)))
  (Gate (ReadZero.L 156135 534 93) (ReadZero.L 153088 156 296) (ReadZero.L 156018 531 556) (ReadZero.L 156014 527 60)))
  (Gate (ReadZero.L 156137 534 94) (ReadZero.L 153103 167 95) (ReadZero.L 156036 531 557) (ReadZero.L 156030 527 61)))
  (Gate (ReadZero.L 156140 534 95) (ReadZero.L 153139 197 64) (ReadZero.L 156055 531 558) (ReadZero.L 156048 527 62)))
  (Gate (ReadZero.L 156143 534 96) (ReadZero.L 153147 247 386) (ReadZero.L 156076 531 559) (ReadZero.L 156069 527 63)))
  (Gate (ReadZero.L 156148 534 97) (ReadZero.L 153172 268 157) (ReadZero.L 156096 531 560) (ReadZero.L 156090 527 64)))
  (Gate (ReadZero.L 156153 534 98) (ReadZero.L 153204 278 708) (ReadZero.L 156111 531 561) (ReadZero.L 156106 527 65)));
 (Join (ReadZero.L 156945 570 64) (Join (ReadZero.L 156935 567 981) (Join (ReadZero.L 156914 564 692) (Join (ReadZero.L 156901 543 782) (Join (ReadZero.L 156898 540 464) (Join (ReadZero.L 156896 539 302) (Join (ReadZero.L 156892 537 59) (Gate (ReadZero.L 156865 534 99) (ReadZero.L 153015 96 76) (ReadZero.L 156733 531 562) (ReadZero.L 156731 527 66))
  (Gate (ReadZero.L 156883 534 100) (ReadZero.L 153066 122 164) (ReadZero.L 156744 531 563) (ReadZero.L 156736 527 67)))
  (Gate (ReadZero.L 156895 534 101) (ReadZero.L 153088 156 296) (ReadZero.L 156771 531 564) (ReadZero.L 156765 527 68)))
  (Gate (ReadZero.L 156897 534 102) (ReadZero.L 153103 167 95) (ReadZero.L 156793 531 565) (ReadZero.L 156782 527 69)))
  (Gate (ReadZero.L 156900 534 103) (ReadZero.L 153139 197 64) (ReadZero.L 156812 531 566) (ReadZero.L 156808 527 70)))
  (Gate (ReadZero.L 156906 534 104) (ReadZero.L 153147 247 386) (ReadZero.L 156814 531 567) (ReadZero.L 156813 527 71)))
  (Gate (ReadZero.L 156925 534 105) (ReadZero.L 153172 268 157) (ReadZero.L 156821 531 568) (ReadZero.L 156817 527 72)))
  (Gate (ReadZero.L 156940 534 106) (ReadZero.L 153204 278 708) (ReadZero.L 156850 531 569) (ReadZero.L 156839 527 73)));
 (Join (ReadZero.L 157625 570 65) (Join (ReadZero.L 157613 567 982) (Join (ReadZero.L 157600 564 693) (Join (ReadZero.L 157588 543 783) (Join (ReadZero.L 157576 540 465) (Join (ReadZero.L 157564 539 303) (Join (ReadZero.L 157556 537 60) (Gate (ReadZero.L 157540 534 107) (ReadZero.L 153015 96 76) (ReadZero.L 157414 531 570) (ReadZero.L 157408 527 74))
  (Gate (ReadZero.L 157551 534 108) (ReadZero.L 153066 122 164) (ReadZero.L 157431 531 571) (ReadZero.L 157425 527 75)))
  (Gate (ReadZero.L 157561 534 109) (ReadZero.L 153088 156 296) (ReadZero.L 157449 531 572) (ReadZero.L 157442 527 76)))
  (Gate (ReadZero.L 157570 534 110) (ReadZero.L 153103 167 95) (ReadZero.L 157463 531 573) (ReadZero.L 157460 527 77)))
  (Gate (ReadZero.L 157582 534 111) (ReadZero.L 153139 197 64) (ReadZero.L 157479 531 574) (ReadZero.L 157475 527 78)))
  (Gate (ReadZero.L 157594 534 112) (ReadZero.L 153147 247 386) (ReadZero.L 157492 531 575) (ReadZero.L 157486 527 79)))
  (Gate (ReadZero.L 157607 534 113) (ReadZero.L 153172 268 157) (ReadZero.L 157505 531 576) (ReadZero.L 157499 527 80)))
  (Gate (ReadZero.L 157619 534 114) (ReadZero.L 153204 278 708) (ReadZero.L 157525 531 577) (ReadZero.L 157519 527 81)));
 (Join (ReadZero.L 158368 570 66) (Join (ReadZero.L 158366 567 983) (Join (ReadZero.L 158358 564 694) (Join (ReadZero.L 158343 543 784) (Join (ReadZero.L 158321 540 466) (Join (ReadZero.L 158299 539 304) (Join (ReadZero.L 158284 537 61) (Gate (ReadZero.L 158269 534 115) (ReadZero.L 153015 96 76) (ReadZero.L 158140 531 578) (ReadZero.L 158134 527 82))
  (Gate (ReadZero.L 158280 534 116) (ReadZero.L 153066 122 164) (ReadZero.L 158157 531 579) (ReadZero.L 158151 527 83)))
  (Gate (ReadZero.L 158288 534 117) (ReadZero.L 153088 156 296) (ReadZero.L 158174 531 580) (ReadZero.L 158168 527 84)))
  (Gate (ReadZero.L 158310 534 118) (ReadZero.L 153103 167 95) (ReadZero.L 158191 531 581) (ReadZero.L 158185 527 85)))
  (Gate (ReadZero.L 158332 534 119) (ReadZero.L 153139 197 64) (ReadZero.L 158206 531 582) (ReadZero.L 158202 527 86)))
  (Gate (ReadZero.L 158354 534 120) (ReadZero.L 153147 247 386) (ReadZero.L 158219 531 583) (ReadZero.L 158214 527 87)))
  (Gate (ReadZero.L 158365 534 121) (ReadZero.L 153172 268 157) (ReadZero.L 158236 531 584) (ReadZero.L 158230 527 88)))
  (Gate (ReadZero.L 158367 534 122) (ReadZero.L 153204 278 708) (ReadZero.L 158253 531 585) (ReadZero.L 158247 527 89)))] (Gate (entry O) (entry O) (entry O) (entry O)).
Definition pages:=[96;122;123;156;167;197;247;268;278;506;507;508;509;511;513;517;519;521;523;524;525;527;531;534;537;539;540;543;564;567;570]%nat.
Definition verified f i:=
 widthb f (preds i) 1 && driven f (branches i) 1 (both (op (preds i)) (op (entry i))) &&
 check f (branches i) (path i).
Lemma all : (let f:=WbRobMask.cache pages in forallb (verified f) (seq 0 8))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma accepted d st i k : observed d st -> (i<8)%nat -> 0<=k<32 ->
 tag st i k=true -> flag st (id (entry i))=true.
Proof.
 intros H I K. pose proof all as X. cbv zeta in X. apply forallb_forall with (x:=i) in X;[|apply in_seq;lia].
 unfold verified in X. rewrite !andb_true_iff in X. destruct X as [[A B] C].
 assert (E:root (path i)=grant i) by (do 8 (destruct i;[reflexivity|]);lia).
 exact (branch_valid pages H _ _ _ _ _ I K E A B C).
Qed.
End StqFastTypeQBGrantPins.
