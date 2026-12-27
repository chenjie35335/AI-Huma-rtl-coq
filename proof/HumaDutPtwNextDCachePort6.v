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
Module PtwDCachePort6.
Import PtwDrobCheck PtwDCache.
Definition w k p n := L k (Z.to_nat p) (Z.to_nat n).
Definition table := [
((PtwDport.Port (w 339673 844 87) (w 204382 516 3) (w 339672 844 53) (w 339671 844 19) (w 385669 10 583) (w 204449 807 233) (w 339456 843 1031)),(w 93782 526 278),[
  Way 63 (w 339456 843 1031) (w 339455 843 997) (w 339454 843 963) (w 385539 10 453) (w 385538 10 452);
  Way 62 (w 339460 843 929) (w 339458 843 895) (w 339457 843 861) (w 385541 10 455) (w 385540 10 454);
  Way 61 (w 339463 843 827) (w 339462 843 793) (w 339461 843 759) (w 385543 10 457) (w 385542 10 456);
  Way 60 (w 339466 843 725) (w 339465 843 691) (w 339464 843 654) (w 385545 10 459) (w 385544 10 458);
  Way 59 (w 339470 843 617) (w 339469 843 580) (w 339468 843 544) (w 385547 10 461) (w 385546 10 460);
  Way 58 (w 339473 843 476) (w 339472 843 440) (w 339471 843 404) (w 385549 10 463) (w 385548 10 462);
  Way 57 (w 339476 843 368) (w 339475 843 332) (w 339474 843 296) (w 385551 10 465) (w 385550 10 464);
  Way 56 (w 339479 843 132) (w 339478 842 591) (w 339477 842 554) (w 385553 10 467) (w 385552 10 466);
  Way 55 (w 339483 842 517) (w 339482 842 480) (w 339481 842 443) (w 385555 10 469) (w 385554 10 468);
  Way 54 (w 339486 842 406) (w 339485 842 369) (w 339484 842 332) (w 385557 10 471) (w 385556 10 470);
  Way 53 (w 339490 842 295) (w 339489 842 258) (w 339487 842 221) (w 385559 10 473) (w 385558 10 472);
  Way 52 (w 339493 842 184) (w 339492 842 147) (w 339491 842 110) (w 385561 10 475) (w 385560 10 474);
  Way 51 (w 339496 842 73) (w 339495 842 36) (w 339494 841 161) (w 385563 10 477) (w 385562 10 476);
  Way 50 (w 339499 841 124) (w 339498 841 87) (w 339497 841 50) (w 385565 10 479) (w 385564 10 478);
  Way 49 (w 339503 841 13) (w 339502 840 245) (w 339501 840 206) (w 385568 10 482) (w 385567 10 481);
  Way 48 (w 339506 840 167) (w 339505 839 168) (w 339504 838 329) (w 385570 10 484) (w 385569 10 483);
  Way 47 (w 339510 838 158) (w 339508 837 664) (w 339507 837 291) (w 385572 10 486) (w 385571 10 485);
  Way 46 (w 339513 836 702) (w 339512 836 205) (w 339511 835 688) (w 385574 10 488) (w 385573 10 487);
  Way 45 (w 339516 835 251) (w 339515 834 552) (w 339514 834 181) (w 385576 10 490) (w 385575 10 489);
  Way 44 (w 339520 834 76) (w 339519 833 414) (w 339518 833 309) (w 385578 10 492) (w 385577 10 491);
  Way 43 (w 339523 833 203) (w 339522 833 93) (w 339521 832 481) (w 385580 10 494) (w 385579 10 493);
  Way 42 (w 339527 832 347) (w 339525 832 211) (w 339524 831 432) (w 385583 10 497) (w 385581 10 495);
  Way 41 (w 339530 831 157) (w 339529 830 876) (w 339528 830 396) (w 385585 10 499) (w 385584 10 498);
  Way 40 (w 339533 829 887) (w 339532 829 441) (w 339531 829 1) (w 385587 10 501) (w 385586 10 500);
  Way 39 (w 339537 828 796) (w 339536 828 685) (w 339535 828 576) (w 385589 10 503) (w 385588 10 502);
  Way 38 (w 339541 828 466) (w 339540 828 361) (w 339538 828 257) (w 385591 10 505) (w 385590 10 504);
  Way 37 (w 339545 828 154) (w 339543 828 50) (w 339542 827 990) (w 385593 10 507) (w 385592 10 506);
  Way 36 (w 339548 827 883) (w 339547 827 780) (w 339546 827 677) (w 385595 10 509) (w 385594 10 508);
  Way 35 (w 339552 827 574) (w 339551 827 470) (w 339550 827 332) (w 385597 10 511) (w 385596 10 510);
  Way 34 (w 339558 827 191) (w 339557 827 47) (w 339556 826 748) (w 385600 10 514) (w 385599 10 513);
  Way 33 (w 339561 826 630) (w 339560 826 501) (w 339559 826 372) (w 385602 10 516) (w 385601 10 515);
  Way 32 (w 339564 826 233) (w 339563 826 159) (w 339562 826 85) (w 385604 10 518) (w 385603 10 517);
  Way 31 (w 339567 825 900) (w 339566 825 698) (w 339565 825 623) (w 385606 10 520) (w 385605 10 519);
  Way 30 (w 339570 825 548) (w 339569 825 473) (w 339568 825 397) (w 385608 10 522) (w 385607 10 521);
  Way 29 (w 339574 825 321) (w 339573 825 177) (w 339572 825 32) (w 385610 10 524) (w 385609 10 523);
  Way 28 (w 339577 824 889) (w 339576 824 745) (w 339575 824 601) (w 385612 10 526) (w 385611 10 525);
  Way 27 (w 339581 824 456) (w 339579 824 311) (w 339578 824 166) (w 385614 10 528) (w 385613 10 527);
  Way 26 (w 339584 824 21) (w 339583 823 908) (w 339582 823 732) (w 385616 10 530) (w 385615 10 529);
  Way 25 (w 339587 823 556) (w 339586 823 380) (w 339585 823 204) (w 385618 10 532) (w 385617 10 531);
  Way 24 (w 339590 823 28) (w 339589 822 895) (w 339588 822 719) (w 385620 10 534) (w 385619 10 533);
  Way 23 (w 339594 822 543) (w 339593 822 171) (w 339591 821 946) (w 385622 10 536) (w 385621 10 535);
  Way 22 (w 339598 821 836) (w 339596 821 725) (w 339595 821 615) (w 385624 10 538) (w 385623 10 537);
  Way 21 (w 339601 821 505) (w 339600 821 394) (w 339599 821 316) (w 385626 10 540) (w 385625 10 539);
  Way 20 (w 339604 821 238) (w 339603 821 155) (w 339602 821 70) (w 385628 10 542) (w 385627 10 541);
  Way 19 (w 339608 820 762) (w 339607 820 527) (w 339606 820 358) (w 385630 10 544) (w 385629 10 543);
  Way 18 (w 339611 820 205) (w 339610 820 54) (w 339609 819 878) (w 385632 10 546) (w 385631 10 545);
  Way 17 (w 339614 819 727) (w 339613 819 575) (w 339612 819 423) (w 385634 10 548) (w 385633 10 547);
  Way 16 (w 339617 819 272) (w 339616 819 121) (w 339615 818 943) (w 385636 10 550) (w 385635 10 549);
  Way 15 (w 339621 818 771) (w 339620 818 585) (w 339619 818 293) (w 385638 10 552) (w 385637 10 551);
  Way 14 (w 339624 818 1) (w 339623 817 824) (w 339622 817 741) (w 385640 10 554) (w 385639 10 553);
  Way 13 (w 339627 817 659) (w 339626 817 576) (w 339625 817 490) (w 385642 10 556) (w 385641 10 555);
  Way 12 (w 339631 817 405) (w 339629 817 321) (w 339628 817 233) (w 385644 10 558) (w 385643 10 557);
  Way 11 (w 339634 817 141) (w 339633 817 49) (w 339632 816 829) (w 385646 10 560) (w 385645 10 559);
  Way 10 (w 339637 816 597) (w 339636 816 296) (w 339635 816 1) (w 385648 10 562) (w 385647 10 561);
  Way 9 (w 339640 815 413) (w 339639 814 273) (w 339638 812 781) (w 385650 10 564) (w 385649 10 563);
  Way 8 (w 339644 812 417) (w 339643 811 446) (w 339641 811 352) (w 385652 10 566) (w 385651 10 565);
  Way 7 (w 339647 811 261) (w 339646 811 108) (w 339645 811 18) (w 385654 10 568) (w 385653 10 567);
  Way 6 (w 339650 810 90) (w 339649 809 588) (w 339648 809 240) (w 385656 10 570) (w 385655 10 569);
  Way 5 (w 339653 809 92) (w 339652 809 11) (w 339651 808 978) (w 385658 10 572) (w 385657 10 571);
  Way 4 (w 339657 808 958) (w 339656 808 802) (w 339655 808 514) (w 385660 10 574) (w 385659 10 573);
  Way 3 (w 339660 808 225) (w 339659 808 65) (w 339658 807 422) (w 385662 10 576) (w 385661 10 575);
  Way 2 (w 339663 807 394) (w 339662 807 375) (w 339661 807 354) (w 385664 10 578) (w 385663 10 577);
  Way 1 (w 339666 807 334) (w 339665 807 314) (w 339664 807 293) (w 385666 10 580) (w 385665 10 579);
  Way 0 (w 339670 807 273) (w 339669 807 252) (w 339668 530 64) (w 385668 10 582) (w 385667 10 581)])].
Definition pages := map Z.to_nat [516;526;530;807;808;809;810;811;812;814;815;816;817;818;819;820;821;822;823;824;825;826;827;828;829;830;831;832;833;834;835;836;837;838;839;840;841;842;843;844].
Definition checked f g (r:PtwDport.port*link*list way) :=
 valid f g (fst (fst r)) (snd (fst r)) (snd r).
Lemma verified c m xs : In (c,m,xs) table -> valid cell ext c m xs=true.
Proof.
  assert (C:forallb (checked (cache cells pages) (cache inputs [9;10]%nat)) table=true)
    by (vm_compute;reflexivity).
  intro E. rewrite <- (restore pages [9;10]%nat).
  exact (proj1 (forallb_forall _ _) C _ E).
Qed.
End PtwDCachePort6.
