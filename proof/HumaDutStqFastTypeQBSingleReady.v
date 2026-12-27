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
From Huma Require Import HumaDutStq HumaDutStqUpdate HumaDutStqWrite HumaDutRobDoneTally
 HumaDutNpcDeepPickCount HumaDutNpcDeepPickCompare HumaDutNpcDeepPickSelect HumaDutNpcDeepIqRoute HumaDutRobDoneOffers.
From Huma Require Import HumaDutNpcDeepBackLeast HumaDutNpcDeepPickOneHot HumaDutNpcDeepIqHistory HumaDutNpcDeepIqLayout HumaDutRobDoneExecute.
From Huma Require Import HumaDutNpcDeepBackGrant HumaDutNpcDeepIqStage.
Module StqFastTypeQBSingleReady.
Import ReadZero.
Record row := Row {valid:link; c0:link; r0:link; c1:link; r1:link; c2:link; ready:link}.
Definition ps:=[103;107;114;118;852;853]%nat.
Local Definition pin_at (k pg i:Z) := ReadZero.L k (Z.to_nat pg) (Z.to_nat i).
Definition rows:=[Row (pin_at 241252 852 856) (pin_at 27579 103 626) (pin_at 27580 107 597) (pin_at 27581 103 627) (pin_at 27582 114 273) (pin_at 27583 103 628) (pin_at 27584 118 91);
Row (pin_at 241615 852 1219) (pin_at 27635 103 629) (pin_at 27636 107 598) (pin_at 27637 103 630) (pin_at 27638 114 274) (pin_at 27639 103 631) (pin_at 27640 118 92);
Row (pin_at 241978 853 97) (pin_at 27692 103 632) (pin_at 27693 107 599) (pin_at 27694 103 633) (pin_at 27695 114 275) (pin_at 27696 103 634) (pin_at 27697 118 93);
Row (pin_at 242341 853 460) (pin_at 27750 103 635) (pin_at 27751 107 600) (pin_at 27752 103 636) (pin_at 27753 114 276) (pin_at 27754 103 637) (pin_at 27755 118 94);
Row (pin_at 242704 853 823) (pin_at 27806 103 638) (pin_at 27807 107 601) (pin_at 27808 103 639) (pin_at 27809 114 277) (pin_at 27810 103 640) (pin_at 27811 118 95);
Row (pin_at 243067 853 1186) (pin_at 27862 103 641) (pin_at 27863 107 602) (pin_at 27864 103 642) (pin_at 27865 114 278) (pin_at 27866 103 643) (pin_at 27867 118 96);
Row (pin_at 243232 853 1351) (pin_at 27919 103 644) (pin_at 27920 107 603) (pin_at 27921 103 645) (pin_at 27923 114 279) (pin_at 27924 103 646) (pin_at 27925 118 97);
Row (pin_at 243265 853 1384) (pin_at 27977 103 647) (pin_at 27978 107 604) (pin_at 27979 103 648) (pin_at 27980 114 280) (pin_at 27981 103 649) (pin_at 27982 118 98);
Row (pin_at 243298 853 1417) (pin_at 28033 103 650) (pin_at 28034 107 605) (pin_at 28035 103 651) (pin_at 28036 114 281) (pin_at 28037 103 652) (pin_at 28038 118 99);
Row (pin_at 243331 853 1450) (pin_at 28089 103 653) (pin_at 28090 107 606) (pin_at 28091 103 654) (pin_at 28092 114 282) (pin_at 28093 103 655) (pin_at 28094 118 100);
Row (pin_at 241285 852 889) (pin_at 28146 103 656) (pin_at 28147 107 607) (pin_at 28148 103 657) (pin_at 28149 114 283) (pin_at 28150 103 658) (pin_at 28151 118 101);
Row (pin_at 241318 852 922) (pin_at 28202 103 659) (pin_at 28203 107 608) (pin_at 28204 103 660) (pin_at 28205 114 284) (pin_at 28206 103 661) (pin_at 28207 118 102);
Row (pin_at 241351 852 955) (pin_at 28258 103 662) (pin_at 28259 107 609) (pin_at 28260 103 663) (pin_at 28261 114 285) (pin_at 28262 103 664) (pin_at 28263 118 103);
Row (pin_at 241384 852 988) (pin_at 28315 103 665) (pin_at 28316 107 610) (pin_at 28317 103 666) (pin_at 28318 114 286) (pin_at 28319 103 667) (pin_at 28320 118 104);
Row (pin_at 241417 852 1021) (pin_at 28372 103 668) (pin_at 28373 107 611) (pin_at 28374 103 669) (pin_at 28375 114 287) (pin_at 28376 103 670) (pin_at 28377 118 105);
Row (pin_at 241450 852 1054) (pin_at 28429 103 671) (pin_at 28430 107 612) (pin_at 28431 103 672) (pin_at 28432 114 288) (pin_at 28433 103 673) (pin_at 28434 118 106);
Row (pin_at 241483 852 1087) (pin_at 28486 103 674) (pin_at 28487 107 613) (pin_at 28488 103 675) (pin_at 28490 114 289) (pin_at 28491 103 676) (pin_at 28492 118 107);
Row (pin_at 241516 852 1120) (pin_at 28544 103 677) (pin_at 28545 107 614) (pin_at 28546 103 678) (pin_at 28547 114 290) (pin_at 28548 103 679) (pin_at 28549 118 108);
Row (pin_at 241549 852 1153) (pin_at 28602 103 680) (pin_at 28603 107 615) (pin_at 28604 103 681) (pin_at 28605 114 291) (pin_at 28606 103 682) (pin_at 28607 118 109);
Row (pin_at 241582 852 1186) (pin_at 28661 103 683) (pin_at 28662 107 616) (pin_at 28663 103 684) (pin_at 28664 114 292) (pin_at 28665 103 685) (pin_at 28666 118 110);
Row (pin_at 241648 852 1252) (pin_at 28720 103 686) (pin_at 28721 107 617) (pin_at 28722 103 687) (pin_at 28723 114 293) (pin_at 28724 103 688) (pin_at 28725 118 111);
Row (pin_at 241681 852 1285) (pin_at 28778 103 689) (pin_at 28779 107 618) (pin_at 28780 103 690) (pin_at 28781 114 294) (pin_at 28782 103 691) (pin_at 28783 118 112);
Row (pin_at 241714 852 1318) (pin_at 28836 103 692) (pin_at 28837 107 619) (pin_at 28838 103 693) (pin_at 28839 114 295) (pin_at 28840 103 694) (pin_at 28841 118 113);
Row (pin_at 241747 852 1351) (pin_at 28895 103 695) (pin_at 28896 107 620) (pin_at 28897 103 696) (pin_at 28898 114 296) (pin_at 28899 103 697) (pin_at 28900 118 114);
Row (pin_at 241780 852 1384) (pin_at 28952 103 698) (pin_at 28954 107 621) (pin_at 28955 103 699) (pin_at 28956 114 297) (pin_at 28957 103 700) (pin_at 28958 118 115);
Row (pin_at 241813 852 1417) (pin_at 29009 103 701) (pin_at 29010 107 622) (pin_at 29011 103 702) (pin_at 29012 114 298) (pin_at 29013 103 703) (pin_at 29014 118 116);
Row (pin_at 241846 852 1450) (pin_at 29065 103 704) (pin_at 29066 107 623) (pin_at 29067 103 705) (pin_at 29068 114 299) (pin_at 29069 103 706) (pin_at 29070 118 117);
Row (pin_at 241879 852 1483) (pin_at 29122 103 707) (pin_at 29123 107 624) (pin_at 29124 103 708) (pin_at 29125 114 300) (pin_at 29127 103 709) (pin_at 29128 118 118);
Row (pin_at 241912 853 31) (pin_at 29180 103 710) (pin_at 29181 107 625) (pin_at 29182 103 711) (pin_at 29183 114 301) (pin_at 29184 103 712) (pin_at 29185 118 119);
Row (pin_at 241945 853 64) (pin_at 29236 103 713) (pin_at 29237 107 626) (pin_at 29238 103 714) (pin_at 29239 114 302) (pin_at 29240 103 715) (pin_at 29241 118 120);
Row (pin_at 242011 853 130) (pin_at 29292 103 716) (pin_at 29293 107 627) (pin_at 29294 103 717) (pin_at 29295 114 303) (pin_at 29296 103 718) (pin_at 29297 118 121);
Row (pin_at 242044 853 163) (pin_at 29350 103 719) (pin_at 29351 107 628) (pin_at 29352 103 720) (pin_at 29353 114 304) (pin_at 29354 103 721) (pin_at 29355 118 122);
Row (pin_at 242077 853 196) (pin_at 29407 103 722) (pin_at 29408 107 629) (pin_at 29409 103 723) (pin_at 29410 114 305) (pin_at 29411 103 724) (pin_at 29412 118 123);
Row (pin_at 242110 853 229) (pin_at 29463 103 725) (pin_at 29464 107 630) (pin_at 29465 103 726) (pin_at 29466 114 306) (pin_at 29467 103 727) (pin_at 29468 118 124);
Row (pin_at 242143 853 262) (pin_at 29519 103 728) (pin_at 29521 107 631) (pin_at 29522 103 729) (pin_at 29523 114 307) (pin_at 29524 103 730) (pin_at 29525 118 125);
Row (pin_at 242176 853 295) (pin_at 29577 103 731) (pin_at 29578 107 632) (pin_at 29579 103 732) (pin_at 29580 114 308) (pin_at 29581 103 733) (pin_at 29582 118 126);
Row (pin_at 242209 853 328) (pin_at 29634 103 734) (pin_at 29635 107 633) (pin_at 29636 103 735) (pin_at 29637 114 309) (pin_at 29638 103 736) (pin_at 29639 118 127);
Row (pin_at 242242 853 361) (pin_at 29690 103 737) (pin_at 29691 107 634) (pin_at 29692 103 738) (pin_at 29693 114 310) (pin_at 29695 103 739) (pin_at 29696 118 128);
Row (pin_at 242275 853 394) (pin_at 29747 103 740) (pin_at 29748 107 635) (pin_at 29749 103 741) (pin_at 29750 114 311) (pin_at 29751 103 742) (pin_at 29752 118 129);
Row (pin_at 242308 853 427) (pin_at 29804 103 743) (pin_at 29805 107 636) (pin_at 29806 103 744) (pin_at 29807 114 312) (pin_at 29808 103 745) (pin_at 29809 118 130);
Row (pin_at 242374 853 493) (pin_at 29861 103 746) (pin_at 29862 107 637) (pin_at 29863 103 747) (pin_at 29864 114 313) (pin_at 29865 103 748) (pin_at 29866 118 131);
Row (pin_at 242407 853 526) (pin_at 29918 103 749) (pin_at 29919 107 638) (pin_at 29920 103 750) (pin_at 29921 114 314) (pin_at 29922 103 751) (pin_at 29923 118 132);
Row (pin_at 242440 853 559) (pin_at 29974 103 752) (pin_at 29975 107 639) (pin_at 29976 103 753) (pin_at 29977 114 315) (pin_at 29978 103 754) (pin_at 29979 118 133);
Row (pin_at 242473 853 592) (pin_at 30030 103 755) (pin_at 30031 107 640) (pin_at 30032 103 756) (pin_at 30033 114 316) (pin_at 30034 103 757) (pin_at 30035 118 134);
Row (pin_at 242506 853 625) (pin_at 30087 103 758) (pin_at 30089 107 641) (pin_at 30090 103 759) (pin_at 30091 114 317) (pin_at 30092 103 760) (pin_at 30093 118 135);
Row (pin_at 242539 853 658) (pin_at 30145 103 761) (pin_at 30146 107 642) (pin_at 30148 103 762) (pin_at 30149 114 318) (pin_at 30150 103 763) (pin_at 30151 118 136);
Row (pin_at 242572 853 691) (pin_at 30203 103 764) (pin_at 30204 107 643) (pin_at 30205 103 765) (pin_at 30207 114 319) (pin_at 30208 103 766) (pin_at 30209 118 137);
Row (pin_at 242605 853 724) (pin_at 30262 103 767) (pin_at 30263 107 644) (pin_at 30264 103 768) (pin_at 30265 114 320) (pin_at 30267 103 769) (pin_at 30268 118 138);
Row (pin_at 242638 853 757) (pin_at 30321 103 770) (pin_at 30322 107 645) (pin_at 30323 103 771) (pin_at 30324 114 321) (pin_at 30325 103 772) (pin_at 30327 118 139);
Row (pin_at 242671 853 790) (pin_at 30380 103 773) (pin_at 30381 107 646) (pin_at 30382 103 774) (pin_at 30383 114 322) (pin_at 30384 103 775) (pin_at 30385 118 140);
Row (pin_at 242737 853 856) (pin_at 30438 103 776) (pin_at 30439 107 647) (pin_at 30440 103 777) (pin_at 30441 114 323) (pin_at 30442 103 778) (pin_at 30443 118 141);
Row (pin_at 242770 853 889) (pin_at 30496 103 779) (pin_at 30497 107 648) (pin_at 30498 103 780) (pin_at 30499 114 324) (pin_at 30500 103 781) (pin_at 30501 118 142);
Row (pin_at 242803 853 922) (pin_at 30553 103 782) (pin_at 30554 107 649) (pin_at 30555 103 783) (pin_at 30556 114 325) (pin_at 30557 103 784) (pin_at 30558 118 143);
Row (pin_at 242836 853 955) (pin_at 30610 103 785) (pin_at 30611 107 650) (pin_at 30612 103 786) (pin_at 30613 114 326) (pin_at 30614 103 787) (pin_at 30615 118 144);
Row (pin_at 242869 853 988) (pin_at 30666 103 788) (pin_at 30668 107 651) (pin_at 30669 103 789) (pin_at 30670 114 327) (pin_at 30671 103 790) (pin_at 30672 118 145);
Row (pin_at 242902 853 1021) (pin_at 30723 103 791) (pin_at 30724 107 652) (pin_at 30725 103 792) (pin_at 30726 114 328) (pin_at 30727 103 793) (pin_at 30728 118 146);
Row (pin_at 242935 853 1054) (pin_at 30780 103 794) (pin_at 30781 107 653) (pin_at 30782 103 795) (pin_at 30783 114 329) (pin_at 30784 103 796) (pin_at 30785 118 147);
Row (pin_at 242968 853 1087) (pin_at 30837 103 797) (pin_at 30838 107 654) (pin_at 30839 103 798) (pin_at 30840 114 330) (pin_at 30842 103 799) (pin_at 30843 118 148);
Row (pin_at 243001 853 1120) (pin_at 30894 103 800) (pin_at 30895 107 655) (pin_at 30896 103 801) (pin_at 30897 114 331) (pin_at 30898 103 802) (pin_at 30899 118 149);
Row (pin_at 243034 853 1153) (pin_at 30950 103 803) (pin_at 30951 107 656) (pin_at 30952 103 804) (pin_at 30953 114 332) (pin_at 30954 103 805) (pin_at 30955 118 150);
Row (pin_at 243100 853 1219) (pin_at 31007 103 806) (pin_at 31008 107 657) (pin_at 31009 103 807) (pin_at 31010 114 333) (pin_at 31011 103 808) (pin_at 31012 118 151);
Row (pin_at 243133 853 1252) (pin_at 31065 103 809) (pin_at 31066 107 658) (pin_at 31067 103 810) (pin_at 31068 114 334) (pin_at 31069 103 811) (pin_at 31070 118 152);
Row (pin_at 243166 853 1285) (pin_at 31121 103 812) (pin_at 31122 107 659) (pin_at 31123 103 813) (pin_at 31124 114 335) (pin_at 31125 103 814) (pin_at 31126 118 153);
Row (pin_at 243199 853 1318) (pin_at 31177 103 815) (pin_at 31178 107 660) (pin_at 31179 103 816) (pin_at 31180 114 336) (pin_at 31181 103 817) (pin_at 31182 118 154)].

Definition z:=L 0 0 0.
Definition at_row i := nth i rows (Row z z z z z z z).
Definition stage f a b c:=shape_b f b 1 && drives_b f c 1 (la (op a) (op b)).
Definition check f p:= shape_b f (valid p) 1 &&
 stage f (valid p) (c0 p) (r0 p) && stage f (r0 p) (c1 p) (r1 p) && stage f (r1 p) (c2 p) (ready p).
Lemma cert : let f:=WbRobMask.cache ps in forallb (check f) rows=true.
Proof. vm_compute;reflexivity. Qed.
Definition live st i:=flag st (id (valid (at_row i))).
Theorem eligible d st i : observed d st -> (i<64)%nat ->
 flag st (id (ready (at_row i)))=true -> live st i=true.
Proof.
 intros H I. pose proof (proj1 (forallb_forall _ _) cert _ (@nth_In _ i rows (Row z z z z z z z) I)) as T.
 change (check (WbRobMask.cache ps) (at_row i)=true) in T.
 unfold check,stage in T. rewrite !andb_true_iff in T. destruct T as (((V & [C0 R0]) & [C1 R1]) & [C2 R2]).
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ R0)
   (tap_bit _ _ H _ _ _ (GprPositiveMask.width _ _ _ V))
   (tap_bit _ _ H _ _ _ (GprPositiveMask.width _ _ _ C0))) as A.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ R1) A
   (tap_bit _ _ H _ _ _ (GprPositiveMask.width _ _ _ C1))) as B.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ R2) B
   (tap_bit _ _ H _ _ _ (GprPositiveMask.width _ _ _ C2))) as C.
 rewrite (ReadRoute.bit_value _ _ _ _ C),!andb_true_iff. intros [[[U _] _] _]. exact U.
Qed.
End StqFastTypeQBSingleReady.
