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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutWbRobMask HumaDutGprOrigin HumaDutGprOriginCert
 HumaDutGprOriginMatch HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutGprCommit HumaDutWb.
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutGprPermit
 HumaDutMatchRoutes HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.
From Huma Require Import HumaDutGprPositiveMask.
From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprPositiveFields.
From Huma Require Import HumaDutGprPositiveFlow HumaDutStqFastTypeFault.
From Huma Require Import HumaDutGprPositiveReplay HumaDutGprAddr HumaDutRdPlan HumaDutRdLookup
 HumaDutRdDecode HumaDutNoWrite HumaDutUpper HumaDutResultRd HumaDutLoadDecode HumaDutUValue.
From Huma Require Import HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutFetchLine
 HumaDutExLoadReplay HumaDutChecker HumaDutCapture0.
From Huma Require Import HumaDutGprPositiveAddress HumaDutStqFastTypePf HumaDutCsrEvent HumaDutGprSplit
 HumaDutGprData HumaDutGprTrace HumaDutRobMask.
From Huma Require Import HumaDutGprPositive HumaDutStqFastTypeRetire HumaDutLdEnable
 HumaDutLdStep HumaDutRdStep HumaDutExDivRoute HumaDutWbRobExplain HumaDutWbRobExecution
 HumaDutWbRobTransition HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobNonzero
 HumaDutWbRobExclusive HumaDutWbRobPacket HumaDutWbRobCommit HumaDutWbRob
 HumaDutArbIssue HumaDutArbExec HumaDutArbInteger HumaDutArbProducer HumaDutArbKill.
From Huma Require Import HumaDutStq HumaDutStqUpdate HumaDutStqWrite HumaDutRobDoneTally HumaDutRobDoneOffers HumaDutRobDoneSend HumaDutRobDoneHead.
From Huma Require Import HumaDutGprIqCount HumaDutGprIqCompare HumaDutGprIqSelect HumaDutGprOpIqRoute
 HumaDutGprIqOneHot HumaDutGprIqHistory HumaDutGprIqLayout HumaDutGprIqStage HumaDutGprIqOrder
 HumaDutGprIqExclusive HumaDutGprIqActive HumaDutGprIqRequest HumaDutGprIqDispatch HumaDutGprIqGrant.
From Huma Require Import HumaDutCsrPathRowReady HumaDutNpcDeepBackFf.
Module CsrPathRowFf.
Import ReadZero GprPermitFast WbRobMask NpcDeepBackFf GprIqStage CsrPathRowReady.
Record row := Row {keep:link; kept:link; add:link; open_:link; pass:link; allow:link; accepted:link; reset:link}.
Definition ps:=[288;519;521;775;776;777;779;780;849;850;851]%nat.
Definition rows:=[
Row (L 17307 519 508) (L 17308 521 562) (L 17309 775 421) (L 53168 288 67) (L 17310 776 14) (L 17311 779 688) (L 17312 780 1) (L 360004 780 410);
Row (L 17380 519 509) (L 17382 521 563) (L 17383 775 426) (L 53168 288 67) (L 17384 776 19) (L 17385 779 689) (L 17386 780 2) (L 359972 780 411);
Row (L 17455 519 510) (L 17456 521 564) (L 17457 775 431) (L 53168 288 67) (L 17458 776 24) (L 17459 779 690) (L 17460 780 3) (L 359936 780 412);
Row (L 17530 519 511) (L 17531 521 565) (L 17532 775 436) (L 53168 288 67) (L 17533 776 29) (L 17534 779 691) (L 17535 780 4) (L 359915 780 413);
Row (L 17603 519 512) (L 17604 521 566) (L 17605 775 441) (L 53168 288 67) (L 17606 776 34) (L 17607 779 692) (L 17608 780 5) (L 359846 780 414);
Row (L 17677 519 513) (L 17678 521 567) (L 17679 775 446) (L 53168 288 67) (L 17680 776 39) (L 17681 779 693) (L 17682 780 6) (L 359831 780 415);
Row (L 17751 519 514) (L 17753 521 568) (L 17754 775 451) (L 53168 288 67) (L 17755 776 44) (L 17756 779 694) (L 17757 780 7) (L 359815 780 416);
Row (L 17826 519 515) (L 17827 521 569) (L 17828 775 456) (L 53168 288 67) (L 17829 776 49) (L 17830 779 695) (L 17831 780 8) (L 359801 780 417);
Row (L 17900 519 516) (L 17901 521 570) (L 17902 775 461) (L 53168 288 67) (L 17903 776 54) (L 17904 779 696) (L 17905 780 9) (L 359386 780 418);
Row (L 17973 519 517) (L 17974 521 571) (L 17975 775 466) (L 53168 288 67) (L 17976 776 59) (L 17977 779 697) (L 17978 780 10) (L 359092 780 419);
Row (L 18048 519 518) (L 18049 521 572) (L 18050 775 471) (L 53168 288 67) (L 18051 776 64) (L 18052 779 698) (L 18053 780 11) (L 358800 780 420);
Row (L 18122 519 519) (L 18124 521 573) (L 18125 775 476) (L 53168 288 67) (L 18126 776 69) (L 18127 779 699) (L 18128 780 12) (L 358752 780 421);
Row (L 18196 519 520) (L 18197 521 574) (L 18198 775 481) (L 53168 288 67) (L 18199 776 74) (L 18200 779 700) (L 18201 780 13) (L 358742 780 422);
Row (L 18270 519 521) (L 18271 521 575) (L 18272 775 486) (L 53168 288 67) (L 18273 776 79) (L 18274 779 701) (L 18275 780 14) (L 358721 780 423);
Row (L 18343 519 522) (L 18344 521 576) (L 18345 775 491) (L 53168 288 67) (L 18346 776 84) (L 18347 779 702) (L 18348 780 15) (L 358482 780 424);
Row (L 18417 519 523) (L 18418 521 577) (L 18419 775 496) (L 53168 288 67) (L 18420 776 89) (L 18421 779 703) (L 18422 780 16) (L 358413 780 425);
Row (L 18490 519 524) (L 18492 521 578) (L 18493 775 501) (L 53168 288 67) (L 18494 776 94) (L 18495 779 704) (L 18496 780 17) (L 358324 780 426);
Row (L 18565 519 525) (L 18566 521 579) (L 18567 775 506) (L 53168 288 67) (L 18568 776 99) (L 18569 779 705) (L 18570 780 18) (L 358301 780 427);
Row (L 18640 519 526) (L 18641 521 580) (L 18642 775 511) (L 53168 288 67) (L 18643 776 104) (L 18644 779 706) (L 18645 780 19) (L 358288 780 428);
Row (L 18714 519 527) (L 18715 521 581) (L 18716 775 516) (L 53168 288 67) (L 18717 776 109) (L 18718 779 707) (L 18719 780 20) (L 358045 780 429);
Row (L 18788 519 528) (L 18789 521 582) (L 18790 775 521) (L 53168 288 67) (L 18791 776 114) (L 18792 779 708) (L 18793 780 21) (L 357994 780 430);
Row (L 18861 519 529) (L 18863 521 583) (L 18864 775 526) (L 53168 288 67) (L 18865 776 119) (L 18866 779 709) (L 18867 780 22) (L 357901 780 431);
Row (L 18938 519 530) (L 18939 521 584) (L 18940 775 531) (L 53168 288 67) (L 18942 776 124) (L 18943 779 710) (L 18944 780 23) (L 357867 780 432);
Row (L 19015 519 531) (L 19016 521 585) (L 19017 775 536) (L 53168 288 67) (L 19018 776 129) (L 19019 779 711) (L 19020 780 24) (L 357860 780 433);
Row (L 19090 519 532) (L 19091 521 586) (L 19092 775 541) (L 53168 288 67) (L 19093 776 134) (L 19094 779 712) (L 19095 780 25) (L 357697 780 434);
Row (L 19167 519 533) (L 19168 521 587) (L 19169 775 546) (L 53168 288 67) (L 19170 776 139) (L 19171 779 713) (L 19172 780 26) (L 357586 780 435);
Row (L 19243 519 534) (L 19244 521 588) (L 19245 775 551) (L 53168 288 67) (L 19246 776 144) (L 19247 779 714) (L 19248 780 27) (L 357503 780 436);
Row (L 19318 519 535) (L 19319 521 589) (L 19320 775 556) (L 53168 288 67) (L 19322 776 149) (L 19323 779 715) (L 19324 780 28) (L 357455 780 437);
Row (L 19393 519 536) (L 19394 521 590) (L 19395 775 561) (L 53168 288 67) (L 19396 776 154) (L 19397 779 716) (L 19398 780 29) (L 357444 780 438);
Row (L 19468 519 537) (L 19469 521 591) (L 19470 775 566) (L 53168 288 67) (L 19471 776 159) (L 19472 779 717) (L 19473 780 30) (L 357423 780 439);
Row (L 19543 519 538) (L 19544 521 592) (L 19545 775 571) (L 53168 288 67) (L 19546 776 164) (L 19547 779 718) (L 19548 780 31) (L 357199 780 440);
Row (L 19617 519 539) (L 19618 521 593) (L 19619 775 576) (L 53168 288 67) (L 19620 776 169) (L 19621 779 719) (L 19622 780 32) (L 357130 780 441);
Row (L 19690 519 540) (L 19691 521 594) (L 19692 775 581) (L 53168 288 67) (L 19694 776 174) (L 19695 779 720) (L 19696 780 33) (L 357047 780 442);
Row (L 19765 519 541) (L 19766 521 595) (L 19767 775 586) (L 53168 288 67) (L 19768 776 179) (L 19769 779 721) (L 19770 780 34) (L 357026 780 443);
Row (L 19840 519 542) (L 19841 521 596) (L 19842 775 591) (L 53168 288 67) (L 19843 776 184) (L 19844 779 722) (L 19845 780 35) (L 357015 780 444);
Row (L 19913 519 543) (L 19914 521 597) (L 19915 775 596) (L 53168 288 67) (L 19916 776 189) (L 19917 779 723) (L 19918 780 36) (L 356791 780 445);
Row (L 19987 519 544) (L 19989 521 598) (L 19990 775 601) (L 53168 288 67) (L 19991 776 194) (L 19992 779 724) (L 19993 780 37) (L 356735 780 446);
Row (L 20062 519 545) (L 20063 521 599) (L 20064 775 606) (L 53168 288 67) (L 20066 776 199) (L 20067 779 725) (L 20068 780 38) (L 356642 780 447);
Row (L 20136 519 546) (L 20137 521 600) (L 20138 775 611) (L 53168 288 67) (L 20139 776 204) (L 20140 779 726) (L 20141 780 39) (L 356603 780 448);
Row (L 20210 519 547) (L 20211 521 601) (L 20212 775 616) (L 53168 288 67) (L 20213 776 209) (L 20214 779 727) (L 20215 780 40) (L 356593 780 449);
Row (L 20285 519 548) (L 20286 521 602) (L 20287 775 621) (L 53168 288 67) (L 20288 776 214) (L 20289 779 728) (L 20290 780 41) (L 356408 780 450);
Row (L 20360 519 549) (L 20361 521 603) (L 20362 775 626) (L 53168 288 67) (L 20363 776 219) (L 20364 779 729) (L 20365 780 42) (L 356286 780 451);
Row (L 20433 519 550) (L 20434 521 604) (L 20435 775 631) (L 53168 288 67) (L 20437 776 224) (L 20438 779 730) (L 20439 780 43) (L 356202 780 452);
Row (L 20507 519 551) (L 20508 521 605) (L 20509 775 636) (L 53168 288 67) (L 20510 776 229) (L 20511 779 731) (L 20512 780 44) (L 356155 780 453);
Row (L 20581 519 552) (L 20582 521 606) (L 20583 775 641) (L 53168 288 67) (L 20584 776 234) (L 20585 779 732) (L 20586 780 45) (L 356144 780 454);
Row (L 20654 519 553) (L 20655 521 607) (L 20656 775 646) (L 53168 288 67) (L 20657 776 239) (L 20658 779 733) (L 20659 780 46) (L 356122 780 455);
Row (L 20728 519 554) (L 20729 521 608) (L 20730 775 651) (L 53168 288 67) (L 20731 776 244) (L 20732 779 734) (L 20733 780 47) (L 355885 780 456);
Row (L 20801 519 555) (L 20802 521 609) (L 20803 775 656) (L 53168 288 67) (L 20805 776 249) (L 20806 779 735) (L 20807 780 48) (L 355812 780 457);
Row (L 20876 519 556) (L 20877 521 610) (L 20878 775 661) (L 53168 288 67) (L 20879 776 254) (L 20881 779 736) (L 20882 780 49) (L 355722 780 458);
Row (L 20954 519 557) (L 20955 521 611) (L 20956 775 666) (L 53168 288 67) (L 20957 776 259) (L 20958 779 737) (L 20959 780 50) (L 355698 780 459);
Row (L 21030 519 558) (L 21031 521 612) (L 21032 775 671) (L 53168 288 67) (L 21033 776 264) (L 21034 779 738) (L 21035 780 51) (L 355686 780 460);
Row (L 21105 519 559) (L 21106 521 613) (L 21107 775 676) (L 53168 288 67) (L 21108 776 269) (L 21109 779 739) (L 21110 780 52) (L 355442 780 461);
Row (L 21181 519 560) (L 21182 521 614) (L 21183 775 681) (L 53168 288 67) (L 21185 776 274) (L 21186 779 740) (L 21187 780 53) (L 355387 780 462);
Row (L 21258 519 561) (L 21259 521 615) (L 21260 775 686) (L 53168 288 67) (L 21261 776 279) (L 21262 779 741) (L 21263 780 54) (L 355285 780 463);
Row (L 21333 519 562) (L 21334 521 616) (L 21335 775 691) (L 53168 288 67) (L 21336 776 284) (L 21337 779 742) (L 21338 780 55) (L 355248 780 464);
Row (L 21409 519 563) (L 21410 521 617) (L 21411 775 696) (L 53168 288 67) (L 21412 776 289) (L 21413 779 743) (L 21414 780 56) (L 355239 780 465);
Row (L 21483 519 564) (L 21484 521 618) (L 21485 775 701) (L 53168 288 67) (L 21486 776 294) (L 21487 779 744) (L 21488 780 57) (L 355049 780 466);
Row (L 21557 519 565) (L 21558 521 619) (L 21559 775 706) (L 53168 288 67) (L 21561 776 299) (L 21562 779 745) (L 21563 780 58) (L 354933 780 467);
Row (L 21631 519 566) (L 21632 521 620) (L 21633 775 711) (L 53168 288 67) (L 21634 776 304) (L 21635 779 746) (L 21636 780 59) (L 354848 780 468);
Row (L 21706 519 567) (L 21707 521 621) (L 21708 775 716) (L 53168 288 67) (L 21709 776 309) (L 21710 779 747) (L 21711 780 60) (L 354802 780 469);
Row (L 21780 519 568) (L 21781 521 622) (L 21782 775 721) (L 53168 288 67) (L 21783 776 314) (L 21784 779 748) (L 21785 780 61) (L 354790 780 470);
Row (L 21855 519 569) (L 21856 521 623) (L 21857 775 726) (L 53168 288 67) (L 21858 776 319) (L 21859 779 749) (L 21860 780 62) (L 354770 780 471);
Row (L 21928 519 570) (L 21929 521 624) (L 21930 775 731) (L 53168 288 67) (L 21932 777 4) (L 21933 779 750) (L 21934 780 63) (L 354532 780 472);
Row (L 22003 519 571) (L 22004 521 625) (L 22005 775 736) (L 53168 288 67) (L 22006 777 9) (L 22007 779 751) (L 22008 780 64) (L 354458 780 473)].
Definition state i := nth i rows (Row z z z z z z z z).
Definition occ i:=valid (at_row i).
Definition enabled:=L 53168 288 67.
Definition check f i:=let p:=state i in
 shape_b f (occ i) 1 && shape_b f (keep p) 1 &&
 drives_b f (kept p) 1 (la (op (occ i)) (op (keep p))) &&
 drives_b f (add p) 1 (VExprBinOp VBinLOr (op (kept p)) (op (we (cell i)))) &&
 shape_b f (allow p) 1 && drives_b f (pass p) 1 (la (op (add p)) (op enabled)) &&
 drives_b f (accepted p) 1 (la (op (pass p)) (op (allow p))) &&
 wired f (reset p) (node 2) (op (accepted p)) (RV.lit 1 0) &&
 ff_b f (occ i) (reset p).
Definition pages:=ps.
Lemma cert : let f:=cache pages in forallb (check f) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma ports i : (i<64)%nat -> let p:=state i in
 atwidth (occ i) 1 /\ atwidth (keep p) 1 /\
 drives (kept p) 1 (la (op (occ i)) (op (keep p))) /\
 drives (add p) 1 (VExprBinOp VBinLOr (op (kept p)) (op (we (cell i)))) /\
 atwidth (allow p) 1 /\ drives (pass p) 1 (la (op (add p)) (op enabled)) /\
 drives (accepted p) 1 (la (op (pass p)) (op (allow p))) /\
 drives (reset p) 1 (ReadZero.keep 1 (op (accepted p))) /\
 saves (occ i) 1 (reset p).
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) cert i (proj2 (in_seq 64 0 i) ltac:(lia))) as T.
 unfold check in T. rewrite !andb_true_iff in T. destruct T as ((((((((A&B)&C)&D)&E)&F)&G)&J)&K).
 refine (conj (GprPositiveMask.width _ _ _ A) (conj (GprPositiveMask.width _ _ _ B) _)).
 refine (conj (GprPositiveMask.extract _ _ _ _ C) (conj (GprPositiveMask.extract _ _ _ _ D) _)).
 refine (conj (GprPositiveMask.width _ _ _ E) (conj (GprPositiveMask.extract _ _ _ _ F) _)).
 exact (conj (GprPositiveMask.extract _ _ _ _ G) (conj (mux _ _ _ _ _ J) (save _ _ _ K))).
Qed.
End CsrPathRowFf.
