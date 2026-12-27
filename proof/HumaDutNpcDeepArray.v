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
From Huma Require Import HumaDutStqPack HumaDutLoadCore.
Import StqPack.
From Huma Require Import HumaDutMatchPort HumaDutPclenBank HumaDutNpc HumaDutMatchFtqRead HumaDutStq.
Import MatchPort PclenBank MatchFtqRead.
From Huma Require Import HumaDutPclenRead HumaDutStqUpdate HumaDutMatchFtqLatch.
From Huma Require Import HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutLoadAddress HumaDutPclenLatch.
Import LoadLogic MatchFtqBus.
Import MatchFtqMask.
From Huma Require Import HumaDutMatchFtqEdge HumaDutPclenMask HumaDutFtqPcBank.
From Huma Require Import HumaDutPclenBus HumaDutNpcDeepMask.
Module NpcDeepArray.
Definition keys := [
255312;255313;255314;255315;255316;255317;255318;255319;
255400;255401;255402;255403;255404;255405;255406;255407;
255488;255489;255490;255491;255492;255493;255494;255495;
255576;255577;255578;255579;255580;255581;255582;255583;
255664;255665;255666;255667;255668;255669;255670;255671;
255752;255753;255754;255755;255756;255757;255758;255759;
255792;255793;255794;255795;255796;255797;255798;255799;
255800;255801;255802;255803;255804;255805;255806;255807;
255808;255809;255810;255811;255812;255813;255814;255815;
255816;255817;255818;255819;255820;255821;255822;255823;
255320;255321;255322;255323;255324;255325;255326;255327;
255328;255329;255330;255331;255332;255333;255334;255335;
255336;255337;255338;255339;255340;255341;255342;255343;
255344;255345;255346;255347;255348;255349;255350;255351;
255352;255353;255354;255355;255356;255357;255358;255359;
255360;255361;255362;255363;255364;255365;255366;255367;
255368;255369;255370;255371;255372;255373;255374;255375;
255376;255377;255378;255379;255380;255381;255382;255383;
255384;255385;255386;255387;255388;255389;255390;255391;
255392;255393;255394;255395;255396;255397;255398;255399;
255408;255409;255410;255411;255412;255413;255414;255415;
255416;255417;255418;255419;255420;255421;255422;255423;
255424;255425;255426;255427;255428;255429;255430;255431;
255432;255433;255434;255435;255436;255437;255438;255439;
255440;255441;255442;255443;255444;255445;255446;255447;
255448;255449;255450;255451;255452;255453;255454;255455;
255456;255457;255458;255459;255460;255461;255462;255463;
255464;255465;255466;255467;255468;255469;255470;255471;
255472;255473;255474;255475;255476;255477;255478;255479;
255480;255481;255482;255483;255484;255485;255486;255487;
255496;255497;255498;255499;255500;255501;255502;255503;
255504;255505;255506;255507;255508;255509;255510;255511;
255512;255513;255514;255515;255516;255517;255518;255519;
255520;255521;255522;255523;255524;255525;255526;255527;
255528;255529;255530;255531;255532;255533;255534;255535;
255536;255537;255538;255539;255540;255541;255542;255543;
255544;255545;255546;255547;255548;255549;255550;255551;
255552;255553;255554;255555;255556;255557;255558;255559;
255560;255561;255562;255563;255564;255565;255566;255567;
255568;255569;255570;255571;255572;255573;255574;255575;
255584;255585;255586;255587;255588;255589;255590;255591;
255592;255593;255594;255595;255596;255597;255598;255599;
255600;255601;255602;255603;255604;255605;255606;255607;
255608;255609;255610;255611;255612;255613;255614;255615;
255616;255617;255618;255619;255620;255621;255622;255623;
255624;255625;255626;255627;255628;255629;255630;255631;
255632;255633;255634;255635;255636;255637;255638;255639;
255640;255641;255642;255643;255644;255645;255646;255647;
255648;255649;255650;255651;255652;255653;255654;255655;
255656;255657;255658;255659;255660;255661;255662;255663;
255672;255673;255674;255675;255676;255677;255678;255679;
255680;255681;255682;255683;255684;255685;255686;255687;
255688;255689;255690;255691;255692;255693;255694;255695;
255696;255697;255698;255699;255700;255701;255702;255703;
255704;255705;255706;255707;255708;255709;255710;255711;
255712;255713;255714;255715;255716;255717;255718;255719;
255720;255721;255722;255723;255724;255725;255726;255727;
255728;255729;255730;255731;255732;255733;255734;255735;
255736;255737;255738;255739;255740;255741;255742;255743;
255744;255745;255746;255747;255748;255749;255750;255751;
255760;255761;255762;255763;255764;255765;255766;255767;
255768;255769;255770;255771;255772;255773;255774;255775;
255776;255777;255778;255779;255780;255781;255782;255783;
255784;255785;255786;255787;255788;255789;255790;255791].
Definition mem := (Cat (Cat (Cat (Cat (Cat (Cat (Cat (Cat (Cat (Leaf 255312 32) (Leaf 255313 32)) (Cat (Leaf 255314 32) (Leaf 255315 32))) (Cat (Cat (Leaf 255316 32) (Leaf 255317 32)) (Cat (Leaf 255318 32) (Leaf 255319 32)))) (Cat (Cat (Cat (Leaf 255400 32) (Leaf 255401 32)) (Cat (Leaf 255402 32) (Leaf 255403 32))) (Cat (Cat (Leaf 255404 32) (Leaf 255405 32)) (Cat (Leaf 255406 32) (Leaf 255407 32))))) (Cat (Cat (Cat (Cat (Leaf 255488 32) (Leaf 255489 32)) (Cat (Leaf 255490 32) (Leaf 255491 32))) (Cat (Cat (Leaf 255492 32) (Leaf 255493 32)) (Cat (Leaf 255494 32) (Leaf 255495 32)))) (Cat (Cat (Cat (Leaf 255576 32) (Leaf 255577 32)) (Cat (Leaf 255578 32) (Leaf 255579 32))) (Cat (Cat (Leaf 255580 32) (Leaf 255581 32)) (Cat (Leaf 255582 32) (Leaf 255583 32)))))) (Cat (Cat (Cat (Cat (Cat (Leaf 255664 32) (Leaf 255665 32)) (Cat (Leaf 255666 32) (Leaf 255667 32))) (Cat (Cat (Leaf 255668 32) (Leaf 255669 32)) (Cat (Leaf 255670 32) (Leaf 255671 32)))) (Cat (Cat (Cat (Leaf 255752 32) (Leaf 255753 32)) (Cat (Leaf 255754 32) (Leaf 255755 32))) (Cat (Cat (Leaf 255756 32) (Leaf 255757 32)) (Cat (Leaf 255758 32) (Leaf 255759 32))))) (Cat (Cat (Cat (Cat (Leaf 255792 32) (Leaf 255793 32)) (Cat (Leaf 255794 32) (Leaf 255795 32))) (Cat (Cat (Leaf 255796 32) (Leaf 255797 32)) (Cat (Leaf 255798 32) (Leaf 255799 32)))) (Cat (Cat (Cat (Leaf 255800 32) (Leaf 255801 32)) (Cat (Leaf 255802 32) (Leaf 255803 32))) (Cat (Cat (Leaf 255804 32) (Leaf 255805 32)) (Cat (Leaf 255806 32) (Leaf 255807 32))))))) (Cat (Cat (Cat (Cat (Cat (Cat (Leaf 255808 32) (Leaf 255809 32)) (Cat (Leaf 255810 32) (Leaf 255811 32))) (Cat (Cat (Leaf 255812 32) (Leaf 255813 32)) (Cat (Leaf 255814 32) (Leaf 255815 32)))) (Cat (Cat (Cat (Leaf 255816 32) (Leaf 255817 32)) (Cat (Leaf 255818 32) (Leaf 255819 32))) (Cat (Cat (Leaf 255820 32) (Leaf 255821 32)) (Cat (Leaf 255822 32) (Leaf 255823 32))))) (Cat (Cat (Cat (Cat (Leaf 255320 32) (Leaf 255321 32)) (Cat (Leaf 255322 32) (Leaf 255323 32))) (Cat (Cat (Leaf 255324 32) (Leaf 255325 32)) (Cat (Leaf 255326 32) (Leaf 255327 32)))) (Cat (Cat (Cat (Leaf 255328 32) (Leaf 255329 32)) (Cat (Leaf 255330 32) (Leaf 255331 32))) (Cat (Cat (Leaf 255332 32) (Leaf 255333 32)) (Cat (Leaf 255334 32) (Leaf 255335 32)))))) (Cat (Cat (Cat (Cat (Cat (Leaf 255336 32) (Leaf 255337 32)) (Cat (Leaf 255338 32) (Leaf 255339 32))) (Cat (Cat (Leaf 255340 32) (Leaf 255341 32)) (Cat (Leaf 255342 32) (Leaf 255343 32)))) (Cat (Cat (Cat (Leaf 255344 32) (Leaf 255345 32)) (Cat (Leaf 255346 32) (Leaf 255347 32))) (Cat (Cat (Leaf 255348 32) (Leaf 255349 32)) (Cat (Leaf 255350 32) (Leaf 255351 32))))) (Cat (Cat (Cat (Cat (Leaf 255352 32) (Leaf 255353 32)) (Cat (Leaf 255354 32) (Leaf 255355 32))) (Cat (Cat (Leaf 255356 32) (Leaf 255357 32)) (Cat (Leaf 255358 32) (Leaf 255359 32)))) (Cat (Cat (Cat (Leaf 255360 32) (Leaf 255361 32)) (Cat (Leaf 255362 32) (Leaf 255363 32))) (Cat (Cat (Leaf 255364 32) (Leaf 255365 32)) (Cat (Leaf 255366 32) (Leaf 255367 32)))))))) (Cat (Cat (Cat (Cat (Cat (Cat (Cat (Leaf 255368 32) (Leaf 255369 32)) (Cat (Leaf 255370 32) (Leaf 255371 32))) (Cat (Cat (Leaf 255372 32) (Leaf 255373 32)) (Cat (Leaf 255374 32) (Leaf 255375 32)))) (Cat (Cat (Cat (Leaf 255376 32) (Leaf 255377 32)) (Cat (Leaf 255378 32) (Leaf 255379 32))) (Cat (Cat (Leaf 255380 32) (Leaf 255381 32)) (Cat (Leaf 255382 32) (Leaf 255383 32))))) (Cat (Cat (Cat (Cat (Leaf 255384 32) (Leaf 255385 32)) (Cat (Leaf 255386 32) (Leaf 255387 32))) (Cat (Cat (Leaf 255388 32) (Leaf 255389 32)) (Cat (Leaf 255390 32) (Leaf 255391 32)))) (Cat (Cat (Cat (Leaf 255392 32) (Leaf 255393 32)) (Cat (Leaf 255394 32) (Leaf 255395 32))) (Cat (Cat (Leaf 255396 32) (Leaf 255397 32)) (Cat (Leaf 255398 32) (Leaf 255399 32)))))) (Cat (Cat (Cat (Cat (Cat (Leaf 255408 32) (Leaf 255409 32)) (Cat (Leaf 255410 32) (Leaf 255411 32))) (Cat (Cat (Leaf 255412 32) (Leaf 255413 32)) (Cat (Leaf 255414 32) (Leaf 255415 32)))) (Cat (Cat (Cat (Leaf 255416 32) (Leaf 255417 32)) (Cat (Leaf 255418 32) (Leaf 255419 32))) (Cat (Cat (Leaf 255420 32) (Leaf 255421 32)) (Cat (Leaf 255422 32) (Leaf 255423 32))))) (Cat (Cat (Cat (Cat (Leaf 255424 32) (Leaf 255425 32)) (Cat (Leaf 255426 32) (Leaf 255427 32))) (Cat (Cat (Leaf 255428 32) (Leaf 255429 32)) (Cat (Leaf 255430 32) (Leaf 255431 32)))) (Cat (Cat (Cat (Leaf 255432 32) (Leaf 255433 32)) (Cat (Leaf 255434 32) (Leaf 255435 32))) (Cat (Cat (Leaf 255436 32) (Leaf 255437 32)) (Cat (Leaf 255438 32) (Leaf 255439 32))))))) (Cat (Cat (Cat (Cat (Cat (Cat (Leaf 255440 32) (Leaf 255441 32)) (Cat (Leaf 255442 32) (Leaf 255443 32))) (Cat (Cat (Leaf 255444 32) (Leaf 255445 32)) (Cat (Leaf 255446 32) (Leaf 255447 32)))) (Cat (Cat (Cat (Leaf 255448 32) (Leaf 255449 32)) (Cat (Leaf 255450 32) (Leaf 255451 32))) (Cat (Cat (Leaf 255452 32) (Leaf 255453 32)) (Cat (Leaf 255454 32) (Leaf 255455 32))))) (Cat (Cat (Cat (Cat (Leaf 255456 32) (Leaf 255457 32)) (Cat (Leaf 255458 32) (Leaf 255459 32))) (Cat (Cat (Leaf 255460 32) (Leaf 255461 32)) (Cat (Leaf 255462 32) (Leaf 255463 32)))) (Cat (Cat (Cat (Leaf 255464 32) (Leaf 255465 32)) (Cat (Leaf 255466 32) (Leaf 255467 32))) (Cat (Cat (Leaf 255468 32) (Leaf 255469 32)) (Cat (Leaf 255470 32) (Leaf 255471 32)))))) (Cat (Cat (Cat (Cat (Cat (Leaf 255472 32) (Leaf 255473 32)) (Cat (Leaf 255474 32) (Leaf 255475 32))) (Cat (Cat (Leaf 255476 32) (Leaf 255477 32)) (Cat (Leaf 255478 32) (Leaf 255479 32)))) (Cat (Cat (Cat (Leaf 255480 32) (Leaf 255481 32)) (Cat (Leaf 255482 32) (Leaf 255483 32))) (Cat (Cat (Leaf 255484 32) (Leaf 255485 32)) (Cat (Leaf 255486 32) (Leaf 255487 32))))) (Cat (Cat (Cat (Cat (Leaf 255496 32) (Leaf 255497 32)) (Cat (Leaf 255498 32) (Leaf 255499 32))) (Cat (Cat (Leaf 255500 32) (Leaf 255501 32)) (Cat (Leaf 255502 32) (Leaf 255503 32)))) (Cat (Cat (Cat (Leaf 255504 32) (Leaf 255505 32)) (Cat (Leaf 255506 32) (Leaf 255507 32))) (Cat (Cat (Leaf 255508 32) (Leaf 255509 32)) (Cat (Leaf 255510 32) (Leaf 255511 32))))))))) (Cat (Cat (Cat (Cat (Cat (Cat (Cat (Cat (Leaf 255512 32) (Leaf 255513 32)) (Cat (Leaf 255514 32) (Leaf 255515 32))) (Cat (Cat (Leaf 255516 32) (Leaf 255517 32)) (Cat (Leaf 255518 32) (Leaf 255519 32)))) (Cat (Cat (Cat (Leaf 255520 32) (Leaf 255521 32)) (Cat (Leaf 255522 32) (Leaf 255523 32))) (Cat (Cat (Leaf 255524 32) (Leaf 255525 32)) (Cat (Leaf 255526 32) (Leaf 255527 32))))) (Cat (Cat (Cat (Cat (Leaf 255528 32) (Leaf 255529 32)) (Cat (Leaf 255530 32) (Leaf 255531 32))) (Cat (Cat (Leaf 255532 32) (Leaf 255533 32)) (Cat (Leaf 255534 32) (Leaf 255535 32)))) (Cat (Cat (Cat (Leaf 255536 32) (Leaf 255537 32)) (Cat (Leaf 255538 32) (Leaf 255539 32))) (Cat (Cat (Leaf 255540 32) (Leaf 255541 32)) (Cat (Leaf 255542 32) (Leaf 255543 32)))))) (Cat (Cat (Cat (Cat (Cat (Leaf 255544 32) (Leaf 255545 32)) (Cat (Leaf 255546 32) (Leaf 255547 32))) (Cat (Cat (Leaf 255548 32) (Leaf 255549 32)) (Cat (Leaf 255550 32) (Leaf 255551 32)))) (Cat (Cat (Cat (Leaf 255552 32) (Leaf 255553 32)) (Cat (Leaf 255554 32) (Leaf 255555 32))) (Cat (Cat (Leaf 255556 32) (Leaf 255557 32)) (Cat (Leaf 255558 32) (Leaf 255559 32))))) (Cat (Cat (Cat (Cat (Leaf 255560 32) (Leaf 255561 32)) (Cat (Leaf 255562 32) (Leaf 255563 32))) (Cat (Cat (Leaf 255564 32) (Leaf 255565 32)) (Cat (Leaf 255566 32) (Leaf 255567 32)))) (Cat (Cat (Cat (Leaf 255568 32) (Leaf 255569 32)) (Cat (Leaf 255570 32) (Leaf 255571 32))) (Cat (Cat (Leaf 255572 32) (Leaf 255573 32)) (Cat (Leaf 255574 32) (Leaf 255575 32))))))) (Cat (Cat (Cat (Cat (Cat (Cat (Leaf 255584 32) (Leaf 255585 32)) (Cat (Leaf 255586 32) (Leaf 255587 32))) (Cat (Cat (Leaf 255588 32) (Leaf 255589 32)) (Cat (Leaf 255590 32) (Leaf 255591 32)))) (Cat (Cat (Cat (Leaf 255592 32) (Leaf 255593 32)) (Cat (Leaf 255594 32) (Leaf 255595 32))) (Cat (Cat (Leaf 255596 32) (Leaf 255597 32)) (Cat (Leaf 255598 32) (Leaf 255599 32))))) (Cat (Cat (Cat (Cat (Leaf 255600 32) (Leaf 255601 32)) (Cat (Leaf 255602 32) (Leaf 255603 32))) (Cat (Cat (Leaf 255604 32) (Leaf 255605 32)) (Cat (Leaf 255606 32) (Leaf 255607 32)))) (Cat (Cat (Cat (Leaf 255608 32) (Leaf 255609 32)) (Cat (Leaf 255610 32) (Leaf 255611 32))) (Cat (Cat (Leaf 255612 32) (Leaf 255613 32)) (Cat (Leaf 255614 32) (Leaf 255615 32)))))) (Cat (Cat (Cat (Cat (Cat (Leaf 255616 32) (Leaf 255617 32)) (Cat (Leaf 255618 32) (Leaf 255619 32))) (Cat (Cat (Leaf 255620 32) (Leaf 255621 32)) (Cat (Leaf 255622 32) (Leaf 255623 32)))) (Cat (Cat (Cat (Leaf 255624 32) (Leaf 255625 32)) (Cat (Leaf 255626 32) (Leaf 255627 32))) (Cat (Cat (Leaf 255628 32) (Leaf 255629 32)) (Cat (Leaf 255630 32) (Leaf 255631 32))))) (Cat (Cat (Cat (Cat (Leaf 255632 32) (Leaf 255633 32)) (Cat (Leaf 255634 32) (Leaf 255635 32))) (Cat (Cat (Leaf 255636 32) (Leaf 255637 32)) (Cat (Leaf 255638 32) (Leaf 255639 32)))) (Cat (Cat (Cat (Leaf 255640 32) (Leaf 255641 32)) (Cat (Leaf 255642 32) (Leaf 255643 32))) (Cat (Cat (Leaf 255644 32) (Leaf 255645 32)) (Cat (Leaf 255646 32) (Leaf 255647 32)))))))) (Cat (Cat (Cat (Cat (Cat (Cat (Cat (Leaf 255648 32) (Leaf 255649 32)) (Cat (Leaf 255650 32) (Leaf 255651 32))) (Cat (Cat (Leaf 255652 32) (Leaf 255653 32)) (Cat (Leaf 255654 32) (Leaf 255655 32)))) (Cat (Cat (Cat (Leaf 255656 32) (Leaf 255657 32)) (Cat (Leaf 255658 32) (Leaf 255659 32))) (Cat (Cat (Leaf 255660 32) (Leaf 255661 32)) (Cat (Leaf 255662 32) (Leaf 255663 32))))) (Cat (Cat (Cat (Cat (Leaf 255672 32) (Leaf 255673 32)) (Cat (Leaf 255674 32) (Leaf 255675 32))) (Cat (Cat (Leaf 255676 32) (Leaf 255677 32)) (Cat (Leaf 255678 32) (Leaf 255679 32)))) (Cat (Cat (Cat (Leaf 255680 32) (Leaf 255681 32)) (Cat (Leaf 255682 32) (Leaf 255683 32))) (Cat (Cat (Leaf 255684 32) (Leaf 255685 32)) (Cat (Leaf 255686 32) (Leaf 255687 32)))))) (Cat (Cat (Cat (Cat (Cat (Leaf 255688 32) (Leaf 255689 32)) (Cat (Leaf 255690 32) (Leaf 255691 32))) (Cat (Cat (Leaf 255692 32) (Leaf 255693 32)) (Cat (Leaf 255694 32) (Leaf 255695 32)))) (Cat (Cat (Cat (Leaf 255696 32) (Leaf 255697 32)) (Cat (Leaf 255698 32) (Leaf 255699 32))) (Cat (Cat (Leaf 255700 32) (Leaf 255701 32)) (Cat (Leaf 255702 32) (Leaf 255703 32))))) (Cat (Cat (Cat (Cat (Leaf 255704 32) (Leaf 255705 32)) (Cat (Leaf 255706 32) (Leaf 255707 32))) (Cat (Cat (Leaf 255708 32) (Leaf 255709 32)) (Cat (Leaf 255710 32) (Leaf 255711 32)))) (Cat (Cat (Cat (Leaf 255712 32) (Leaf 255713 32)) (Cat (Leaf 255714 32) (Leaf 255715 32))) (Cat (Cat (Leaf 255716 32) (Leaf 255717 32)) (Cat (Leaf 255718 32) (Leaf 255719 32))))))) (Cat (Cat (Cat (Cat (Cat (Cat (Leaf 255720 32) (Leaf 255721 32)) (Cat (Leaf 255722 32) (Leaf 255723 32))) (Cat (Cat (Leaf 255724 32) (Leaf 255725 32)) (Cat (Leaf 255726 32) (Leaf 255727 32)))) (Cat (Cat (Cat (Leaf 255728 32) (Leaf 255729 32)) (Cat (Leaf 255730 32) (Leaf 255731 32))) (Cat (Cat (Leaf 255732 32) (Leaf 255733 32)) (Cat (Leaf 255734 32) (Leaf 255735 32))))) (Cat (Cat (Cat (Cat (Leaf 255736 32) (Leaf 255737 32)) (Cat (Leaf 255738 32) (Leaf 255739 32))) (Cat (Cat (Leaf 255740 32) (Leaf 255741 32)) (Cat (Leaf 255742 32) (Leaf 255743 32)))) (Cat (Cat (Cat (Leaf 255744 32) (Leaf 255745 32)) (Cat (Leaf 255746 32) (Leaf 255747 32))) (Cat (Cat (Leaf 255748 32) (Leaf 255749 32)) (Cat (Leaf 255750 32) (Leaf 255751 32)))))) (Cat (Cat (Cat (Cat (Cat (Leaf 255760 32) (Leaf 255761 32)) (Cat (Leaf 255762 32) (Leaf 255763 32))) (Cat (Cat (Leaf 255764 32) (Leaf 255765 32)) (Cat (Leaf 255766 32) (Leaf 255767 32)))) (Cat (Cat (Cat (Leaf 255768 32) (Leaf 255769 32)) (Cat (Leaf 255770 32) (Leaf 255771 32))) (Cat (Cat (Leaf 255772 32) (Leaf 255773 32)) (Cat (Leaf 255774 32) (Leaf 255775 32))))) (Cat (Cat (Cat (Cat (Leaf 255776 32) (Leaf 255777 32)) (Cat (Leaf 255778 32) (Leaf 255779 32))) (Cat (Cat (Leaf 255780 32) (Leaf 255781 32)) (Cat (Leaf 255782 32) (Leaf 255783 32)))) (Cat (Cat (Cat (Leaf 255784 32) (Leaf 255785 32)) (Cat (Leaf 255786 32) (Leaf 255787 32))) (Cat (Cat (Leaf 255788 32) (Leaf 255789 32)) (Cat (Leaf 255790 32) (Leaf 255791 32)))))))))).
Lemma layout st : FtqPcBank.contents st = map (word st) keys.
Proof. reflexivity. Qed.
Lemma array_ok : PclenBank.ok mem.
Proof. vm_compute. reflexivity. Qed.
Lemma vector_ok : expr mem = FtqPcBank.vector.
Proof. vm_compute. reflexivity. Qed.
Lemma base d st : observed d st -> good d st 16384 FtqPcBank.vector (pack st mem).
Proof.
  intro H. rewrite <- vector_ok. exact (PclenBus.contents _ _ H _ array_ok).
Qed.
Definition dest_ff k := Tap k 32 None 862 (Z.to_nat (k-254732)).
Definition offset n := 16384-(Z.of_nat n+1)*32.
Definition pc_next n := Tap 332181 16384 (Some (offset n)) 364 2.
Definition target n := Some (RV.Eqn (nth n keys 0) 32 true None (RV.resize 32 (tap_expr 32 (pc_next n)))).
Definition actual (rs:list RV.equation) n := nth_error rs (Z.to_nat (nth n keys 0 -254732)).
Lemma array_ff : map (actual (bank 862)) (seq O 512) = map target (seq O 512).
Proof. vm_compute. reflexivity. Qed.
Lemma checked n : (n<512)%nat -> Capture.ff 32 (dest_ff (nth n keys 0)) (pc_next n).
Proof.
  intro N. pose proof (f_equal (fun xs => nth_error xs n) array_ff) as E. cbv beta in E.
  rewrite !nth_error_map,nth_error_seq,(proj2 (Nat.ltb_lt _ _) N) in E.
  cbn [option_map Nat.add] in E. apply MatchFtqLatch.Some_inj in E.
  unfold Capture.ff. split;[reflexivity|]. split;[lia|]. split.
  - change (proper 32 (pc_next n)). unfold proper,pc_next. cbn [size key Bus.offset Bus.page Bus.index].
    split;[vm_compute;auto|]. unfold offset. cbn [Bus.size]. lia.
  - change (row_at cells 862 (Z.to_nat (nth n keys 0 -254732)) = target n).
    unfold actual,bank in E. unfold row_at. destruct (nth_error cells 862) as [s|];[destruct (RV.decode s)|];auto;
      destruct (Z.to_nat _);exact E.
Qed.
Lemma latch seed env snapshots j n : DutTrace.legal seed env snapshots (S j) -> (n<512)%nat ->
  nth n (FtqPcBank.contents (fst (snapshots (S j)))) 0 =
  bitSlice (word (fst (snapshots j)) 332181) (offset n) (offset n + 32).
Proof.
  intros L N. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  pose proof (Capture.capture _ _ _ H U _ _ _ (checked n N)) as E.
  rewrite layout. rewrite (nth_indep _ _ (word (fst (snapshots (S j))) 0)) by (rewrite map_length;exact N).
  rewrite map_nth. exact E.
Qed.
End NpcDeepArray.
