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
From Huma Require Import HumaDutStqFastTypeQBNowEdge .
From Huma Require Import HumaDutStqFastTypeQBFree HumaDutStqFastTypeQBGrantTree HumaDutStqFastTypeQBGrantPins.
From Huma Require Import HumaDutStqFastTypeQBSlots HumaDutWbRobMask HumaDutRobDoneTally HumaDutRobDoneEnqueue.
From Huma Require Import HumaDutStqFastTypeQBRankPins HumaDutNpcNextCond.
From Huma Require Import HumaDutStqFastTypeQBRank HumaDutStqFastTypeQBFire.
From Huma Require Import HumaDutStqFastTypeQBSelection HumaDutPtwNextOneHot.
From Huma Require Import HumaDutStqFastTypeQBOne HumaDutStqFastTypeQBUnion HumaDutReclaim.
From Huma Require Import HumaDutStqFastTypeQBEncode .
Module StqFastTypeQBCodePins.
Import StqFastTypeQBEncode StqFastTypeQBGrantTree.
Definition acc i j:=nth j (nth i [
  [(ReadZero.L 153543 531 527);(ReadZero.L 153553 534 65);(ReadZero.L 153562 537 53);(ReadZero.L 153568 539 296);(ReadZero.L 153578 540 457);(ReadZero.L 153587 543 776);(ReadZero.L 153594 564 687);(ReadZero.L 153612 567 976);(ReadZero.L 153628 570 59);(ReadZero.L 153640 573 41);(ReadZero.L 153650 574 1038);(ReadZero.L 153661 577 149);(ReadZero.L 153665 579 587);(ReadZero.L 153672 584 855);(ReadZero.L 153688 586 119);(ReadZero.L 153690 619 254);(ReadZero.L 153701 620 642);(ReadZero.L 153713 621 732);(ReadZero.L 153725 623 106);(ReadZero.L 153738 640 16);(ReadZero.L 153751 641 474);(ReadZero.L 153769 642 663);(ReadZero.L 153789 643 573);(ReadZero.L 153805 644 355);(ReadZero.L 153806 649 119);(ReadZero.L 153821 649 757);(ReadZero.L 153838 650 992);(ReadZero.L 153854 743 183);(ReadZero.L 153867 744 468);(ReadZero.L 153868 745 258)];
  [(ReadZero.L 154265 573 42);(ReadZero.L 154274 574 1039);(ReadZero.L 154276 577 150);(ReadZero.L 154285 579 588);(ReadZero.L 154287 584 856);(ReadZero.L 154297 586 120);(ReadZero.L 154298 619 255);(ReadZero.L 154305 620 643);(ReadZero.L 154307 621 733);(ReadZero.L 154320 623 107);(ReadZero.L 154331 640 17);(ReadZero.L 154337 641 475);(ReadZero.L 154343 642 664);(ReadZero.L 154346 643 574);(ReadZero.L 154347 644 356);(ReadZero.L 154348 649 120);(ReadZero.L 154352 649 758);(ReadZero.L 154362 650 993);(ReadZero.L 154371 743 184);(ReadZero.L 154379 744 469);(ReadZero.L 154385 745 259);(ReadZero.L 154395 754 38);(ReadZero.L 154405 756 259);(ReadZero.L 154423 763 166);(ReadZero.L 154437 765 185);(ReadZero.L 154448 765 813);(ReadZero.L 154459 766 587);(ReadZero.L 154468 767 858);(ReadZero.L 154471 768 678);(ReadZero.L 154482 775 403)];
  [(ReadZero.L 154878 573 45);(ReadZero.L 154883 574 1042);(ReadZero.L 154895 577 153);(ReadZero.L 154903 579 591);(ReadZero.L 154909 584 861);(ReadZero.L 154924 586 126);(ReadZero.L 154932 619 261);(ReadZero.L 154944 620 648);(ReadZero.L 154960 621 738);(ReadZero.L 154975 623 112);(ReadZero.L 154994 640 21);(ReadZero.L 155013 641 477);(ReadZero.L 155019 642 667);(ReadZero.L 155026 643 586);(ReadZero.L 155044 648 45);(ReadZero.L 155058 649 156);(ReadZero.L 155075 649 793);(ReadZero.L 155080 650 1028);(ReadZero.L 155086 743 219);(ReadZero.L 155091 744 504);(ReadZero.L 155095 745 293);(ReadZero.L 155103 754 73);(ReadZero.L 155105 756 295);(ReadZero.L 155112 763 202);(ReadZero.L 155113 765 188);(ReadZero.L 155131 765 816);(ReadZero.L 155139 766 590);(ReadZero.L 155148 767 860);(ReadZero.L 155151 768 679);(ReadZero.L 155154 775 404)];
  [(ReadZero.L 155607 573 47);(ReadZero.L 155610 574 1044);(ReadZero.L 155611 577 155);(ReadZero.L 155612 579 592);(ReadZero.L 155613 584 862);(ReadZero.L 155616 586 127);(ReadZero.L 155617 619 262);(ReadZero.L 155618 620 649);(ReadZero.L 155619 621 739);(ReadZero.L 155625 623 113);(ReadZero.L 155631 640 22);(ReadZero.L 155632 641 478);(ReadZero.L 155640 642 668);(ReadZero.L 155649 643 587);(ReadZero.L 155658 648 46);(ReadZero.L 155668 649 157);(ReadZero.L 155674 649 794);(ReadZero.L 155685 650 1029);(ReadZero.L 155695 743 220);(ReadZero.L 155706 744 505);(ReadZero.L 155717 745 294);(ReadZero.L 155725 754 74);(ReadZero.L 155736 756 296);(ReadZero.L 155747 763 203);(ReadZero.L 155758 765 189);(ReadZero.L 155770 765 817);(ReadZero.L 155779 766 591);(ReadZero.L 155787 767 861);(ReadZero.L 155795 768 680);(ReadZero.L 155806 775 405)];
  [(ReadZero.L 156187 573 49);(ReadZero.L 156199 574 1046);(ReadZero.L 156209 577 157);(ReadZero.L 156220 579 593);(ReadZero.L 156236 584 863);(ReadZero.L 156256 586 128);(ReadZero.L 156277 619 263);(ReadZero.L 156298 620 650);(ReadZero.L 156319 621 740);(ReadZero.L 156341 623 114);(ReadZero.L 156362 640 23);(ReadZero.L 156376 641 479);(ReadZero.L 156383 642 669);(ReadZero.L 156394 643 588);(ReadZero.L 156406 648 47);(ReadZero.L 156417 649 158);(ReadZero.L 156428 649 795);(ReadZero.L 156439 650 1030);(ReadZero.L 156450 743 221);(ReadZero.L 156460 744 506);(ReadZero.L 156467 745 295);(ReadZero.L 156478 754 75);(ReadZero.L 156489 756 297);(ReadZero.L 156500 763 204);(ReadZero.L 156511 765 190);(ReadZero.L 156522 765 818);(ReadZero.L 156532 766 592);(ReadZero.L 156542 767 862);(ReadZero.L 156549 768 681);(ReadZero.L 156560 775 406)];
  [(ReadZero.L 156984 573 51);(ReadZero.L 157002 574 1048);(ReadZero.L 157019 577 159);(ReadZero.L 157032 579 594);(ReadZero.L 157050 584 864);(ReadZero.L 157059 586 129);(ReadZero.L 157060 619 264);(ReadZero.L 157065 620 651);(ReadZero.L 157066 621 741);(ReadZero.L 157070 623 115);(ReadZero.L 157079 640 24);(ReadZero.L 157080 641 480);(ReadZero.L 157088 642 670);(ReadZero.L 157105 643 589);(ReadZero.L 157112 648 48);(ReadZero.L 157115 649 159);(ReadZero.L 157123 649 796);(ReadZero.L 157131 650 1031);(ReadZero.L 157137 743 222);(ReadZero.L 157139 744 507);(ReadZero.L 157148 745 296);(ReadZero.L 157156 754 76);(ReadZero.L 157167 756 298);(ReadZero.L 157178 763 205);(ReadZero.L 157190 765 191);(ReadZero.L 157201 765 819);(ReadZero.L 157212 766 593);(ReadZero.L 157222 767 863);(ReadZero.L 157229 768 682);(ReadZero.L 157241 775 407)];
  [(ReadZero.L 157667 573 53);(ReadZero.L 157678 574 1050);(ReadZero.L 157689 577 161);(ReadZero.L 157700 579 595);(ReadZero.L 157711 584 865);(ReadZero.L 157720 586 130);(ReadZero.L 157728 619 265);(ReadZero.L 157738 620 652);(ReadZero.L 157749 621 742);(ReadZero.L 157760 623 116);(ReadZero.L 157771 640 25);(ReadZero.L 157782 641 481);(ReadZero.L 157793 642 671);(ReadZero.L 157804 643 590);(ReadZero.L 157811 648 49);(ReadZero.L 157822 649 160);(ReadZero.L 157833 649 797);(ReadZero.L 157844 650 1032);(ReadZero.L 157856 743 223);(ReadZero.L 157867 744 508);(ReadZero.L 157878 745 297);(ReadZero.L 157887 754 77);(ReadZero.L 157894 756 299);(ReadZero.L 157905 763 206);(ReadZero.L 157916 765 192);(ReadZero.L 157927 765 820);(ReadZero.L 157938 766 594);(ReadZero.L 157949 767 864);(ReadZero.L 157960 768 683);(ReadZero.L 157969 775 408)];
  [(ReadZero.L 158369 573 55);(ReadZero.L 158370 574 1052);(ReadZero.L 158371 577 163);(ReadZero.L 158373 579 596);(ReadZero.L 158374 584 866);(ReadZero.L 158375 586 131);(ReadZero.L 158376 619 266);(ReadZero.L 158377 620 653);(ReadZero.L 158379 621 743);(ReadZero.L 158380 623 117);(ReadZero.L 158381 640 26);(ReadZero.L 158382 641 482);(ReadZero.L 158386 642 672);(ReadZero.L 158395 643 591);(ReadZero.L 158402 648 50);(ReadZero.L 158403 649 161);(ReadZero.L 158404 649 798);(ReadZero.L 158405 650 1033);(ReadZero.L 158406 743 224);(ReadZero.L 158407 744 509);(ReadZero.L 158408 745 298);(ReadZero.L 158409 754 78);(ReadZero.L 158412 756 300);(ReadZero.L 158432 763 207);(ReadZero.L 158446 765 193);(ReadZero.L 158461 766 0);(ReadZero.L 158480 766 595);(ReadZero.L 158495 767 865);(ReadZero.L 158510 768 684);(ReadZero.L 158528 775 409)]] []) (ReadZero.L 0 0 0).
Definition encoded i:=nth i [(ReadZero.L 153868 745 258);(ReadZero.L 154482 775 403);(ReadZero.L 155154 775 404);(ReadZero.L 155806 775 405);(ReadZero.L 156560 775 406);(ReadZero.L 157241 775 407);(ReadZero.L 157969 775 408);(ReadZero.L 158528 775 409)] (ReadZero.L 0 0 0).
Definition earlier i n:=match n with O=>piece_at i 1 | S j=>op (acc i j) end.
Definition pages:=[531;534;537;539;540;543;564;567;570;573;574;577;579;584;586;619;620;621;623;640;641;642;643;644;648;649;650;743;744;745;754;756;763;765;766;767;768;775]%nat.
Definition tested f i n:=driven f (acc i n) 5 (VExprBinOp VBinBOr (earlier i n) (piece_at i (S (S n)))).
Lemma all : (let f:=WbRobMask.cache pages in forallb (fun i=>forallb (tested f i) (seq 0 30)) (seq 0 8))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pins i n : (i<8)%nat -> (n<30)%nat ->
 drives (acc i n) 5 (VExprBinOp VBinBOr (earlier i n) (piece_at i (S (S n)))).
Proof.
 intros I N. pose proof all as X. cbv zeta in X.
 apply forallb_forall with (x:=i) in X;[|apply in_seq;lia].
 apply forallb_forall with (x:=n) in X;[|apply in_seq;lia].
 exact (sound pages _ _ _ X).
Qed.
Lemma last i : (i<8)%nat -> encoded i=acc i 29.
Proof. intro I. do 8 (destruct i;[reflexivity|]);lia. Qed.
End StqFastTypeQBCodePins.
