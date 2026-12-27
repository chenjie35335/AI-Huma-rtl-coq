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
From Huma Require Import HumaDutArbGate HumaDutExMulMask.
From Huma Require Import HumaDutGprIqMask HumaDutGprOpIqPacket HumaDutGprOpIqRoute.
From Huma Require Import HumaDutNpcDeepLdIqLayout HumaDutNpcDeepLdIqWrite HumaDutStqFastTypeAmoCond.
Module NpcDeepLdIqStage.
Import MatchTree MatchExtract GprIqMask NpcDeepLdIqLayout NpcDeepLdIqWrite WbRobMask.
Record item:=Item {we:link; source:link; flags32:link; dst:link}.
Definition entries:=[
 Item (L 22920 745 318) (L 22942 763 641) (L 22971 765 476) (L 353932 766 282);
 Item (L 22981 745 320) (L 23003 763 642) (L 23033 765 478) (L 353911 766 284);
 Item (L 23042 745 322) (L 23064 763 643) (L 23094 765 480) (L 353679 766 286);
 Item (L 23104 745 324) (L 23126 763 644) (L 23155 765 482) (L 353602 766 288);
 Item (L 23164 745 326) (L 23186 763 645) (L 23215 765 484) (L 353513 766 290);
 Item (L 23225 745 328) (L 23248 763 646) (L 23277 765 486) (L 353492 766 292);
 Item (L 23286 745 330) (L 23309 763 647) (L 23338 765 488) (L 353481 766 294);
 Item (L 23348 746 1) (L 23370 763 648) (L 23399 765 490) (L 353270 766 296);
 Item (L 23408 746 3) (L 23430 763 649) (L 23459 765 492) (L 353217 766 298);
 Item (L 23469 746 5) (L 23492 763 650) (L 23521 765 494) (L 353122 766 300);
 Item (L 23531 746 7) (L 23553 763 651) (L 23582 765 496) (L 353087 766 302);
 Item (L 23592 746 9) (L 23614 763 652) (L 23643 765 498) (L 353080 766 304);
 Item (L 23652 746 11) (L 23674 763 653) (L 23703 765 500) (L 352895 766 306);
 Item (L 23714 746 13) (L 23736 763 654) (L 23765 765 502) (L 352785 766 308);
 Item (L 23775 746 15) (L 23797 763 655) (L 23826 765 504) (L 352709 766 310);
 Item (L 23836 746 17) (L 23858 763 656) (L 23887 765 506) (L 352664 766 312);
 Item (L 23896 746 19) (L 23918 763 657) (L 23947 765 508) (L 352656 766 314);
 Item (L 23958 746 21) (L 23980 763 658) (L 24009 765 510) (L 352636 766 316);
 Item (L 24020 746 23) (L 24043 763 659) (L 24072 765 512) (L 352422 766 318);
 Item (L 24082 747 1) (L 24105 763 660) (L 24134 765 514) (L 352351 766 320);
 Item (L 24145 747 3) (L 24167 763 661) (L 24198 765 516) (L 352259 766 322);
 Item (L 24208 747 5) (L 24230 763 662) (L 24261 765 518) (L 352237 766 324);
 Item (L 24271 747 7) (L 24294 763 663) (L 24323 765 520) (L 352224 766 326);
 Item (L 24333 747 9) (L 24356 764 0) (L 24385 765 522) (L 351978 766 328);
 Item (L 24396 747 11) (L 24419 764 1) (L 24448 765 524) (L 351921 766 330);
 Item (L 24458 747 13) (L 24480 764 2) (L 24509 765 526) (L 351821 766 332);
 Item (L 24518 747 15) (L 24540 764 3) (L 24569 765 528) (L 351784 766 334);
 Item (L 24579 747 17) (L 24601 764 4) (L 24630 765 530) (L 351777 766 336);
 Item (L 24639 747 19) (L 24662 764 5) (L 24691 765 532) (L 351586 766 338);
 Item (L 24701 747 21) (L 24724 764 6) (L 24753 765 534) (L 351472 766 340);
 Item (L 24763 747 23) (L 24785 764 7) (L 24814 765 536) (L 351389 766 342);
 Item (L 24824 748 1) (L 24846 764 8) (L 24875 765 538) (L 351343 766 344);
 Item (L 24884 748 3) (L 24906 764 9) (L 24935 765 540) (L 351331 766 346);
 Item (L 24946 748 5) (L 24968 764 10) (L 24997 765 542) (L 351311 766 348);
 Item (L 25008 748 7) (L 25030 764 11) (L 25059 765 544) (L 351076 766 350);
 Item (L 25069 748 9) (L 25091 764 12) (L 25120 765 546) (L 351002 766 352);
 Item (L 25129 748 11) (L 25151 764 13) (L 25180 765 548) (L 350911 766 354);
 Item (L 25191 748 13) (L 25213 764 14) (L 25242 765 550) (L 350881 766 356);
 Item (L 25252 748 15) (L 25274 764 15) (L 25303 765 552) (L 350868 766 358);
 Item (L 25313 748 17) (L 25335 764 16) (L 25364 765 554) (L 350619 766 360);
 Item (L 25373 748 19) (L 25395 764 17) (L 25425 765 556) (L 350565 766 362);
 Item (L 25435 748 21) (L 25457 764 18) (L 25487 765 558) (L 350466 766 364);
 Item (L 25496 748 23) (L 25518 764 19) (L 25547 765 560) (L 350428 766 366);
 Item (L 25557 749 1) (L 25579 764 20) (L 25610 765 562) (L 350420 766 368);
 Item (L 25620 749 3) (L 25644 764 21) (L 25673 765 564) (L 350234 766 370);
 Item (L 25683 749 5) (L 25707 764 22) (L 25736 765 566) (L 350120 766 372);
 Item (L 25747 749 7) (L 25769 764 23) (L 25799 765 568) (L 350036 766 374);
 Item (L 25809 749 9) (L 25831 764 24) (L 25861 765 570) (L 349988 766 376);
 Item (L 25871 749 11) (L 25895 764 25) (L 25924 765 572) (L 349978 766 378);
 Item (L 25934 749 13) (L 25958 764 26) (L 25987 765 574) (L 349956 766 380);
 Item (L 25997 749 15) (L 26019 764 27) (L 26048 765 576) (L 349713 766 382);
 Item (L 26058 749 17) (L 26080 764 28) (L 26109 765 578) (L 349645 766 384);
 Item (L 26119 749 19) (L 26141 764 29) (L 26170 765 580) (L 349562 766 386);
 Item (L 26181 749 21) (L 26203 764 30) (L 26232 765 582) (L 349541 766 388);
 Item (L 26241 749 23) (L 26263 764 31) (L 26292 765 584) (L 349529 766 390);
 Item (L 26302 750 1) (L 26324 764 32) (L 26353 765 586) (L 349289 766 392);
 Item (L 26362 750 3) (L 26384 764 33) (L 26413 765 588) (L 349233 766 394);
 Item (L 26423 750 5) (L 26445 764 34) (L 26474 765 590) (L 349137 766 396);
 Item (L 26483 750 7) (L 26505 764 35) (L 26534 765 592) (L 349098 766 398);
 Item (L 26544 750 9) (L 26566 764 36) (L 26596 765 594) (L 349091 766 400);
 Item (L 26605 750 11) (L 26627 764 37) (L 26657 765 596) (L 348930 766 402);
 Item (L 26667 750 13) (L 26689 764 38) (L 26719 765 598) (L 348823 766 404);
 Item (L 26728 750 15) (L 26750 764 39) (L 26779 765 600) (L 348743 766 406);
 Item (L 26789 750 17) (L 26811 764 40) (L 26840 765 602) (L 348696 766 408)].
Definition cell i:=nth i entries (Item (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0)).
Definition fresh i:=GprIqMask.top (NpcDeepLdIqWrite.route i).
Definition merged_bus a:=
 Cat (Field 95 (t (source a) 165 70))
   (Cat (Field 32 (NpcDeepLdIqLayout.full (flags32 a) 32)) (Field 38 (t (source a) 165 0))).
Definition active st i:=flag st (id (we (cell i))).
Definition ps:=[745;746;747;748;749;750;762;763;764;765;766]%nat.
Definition check f i:=let a:=cell i in
 shape_b f (we a) 1 && shape_b f (fresh i) 165 && shape_b f (flags32 a) 32 &&
 StqFastTypeAmoCond.wired f (source a) (op (we a)) (op (fresh i)) (expr (stored i)) &&
 StqFastTypeAmoCond.wired f (dst a) (node 2) (expr (merged_bus a)) (RV.lit 165 0).
Lemma certificate: let f:=cache ps in forallb (check f) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma verified i : (i<64)%nat -> let a:=cell i in
 atwidth (we a) 1 /\ atwidth (fresh i) 165 /\
 drives (source a) 165 (VExprCond (op (we a)) (op (fresh i)) (expr (stored i))) /\
 drives (dst a) 165 (VExprCond (node 2) (expr (merged_bus a)) (RV.lit 165 0)) /\
 well (merged_bus a).
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) certificate i (proj2 (in_seq 64 0 i) ltac:(lia))) as D.
 unfold check in D. cbv zeta in D |- *. rewrite !andb_true_iff in D.
 destruct D as [[[[A B] C] E] F].
 pose proof (StqFastTypeAmoCond.mux _ _ _ _ _ E) as R.
 pose proof (width_of _ _ _ R) as W.
 refine (conj (GprPositiveMask.width _ _ _ A) (conj (GprPositiveMask.width _ _ _ B)
    (conj R (conj (StqFastTypeAmoCond.mux _ _ _ _ _ F) _)))).
 cbn [merged_bus well width_of_tree proper t NpcDeepLdIqLayout.full offset size].
 pose proof (GprPositiveMask.width _ _ _ C) as Z.
 repeat apply conj;first [exact W|exact Z|cbn [t NpcDeepLdIqLayout.full offset size];lia].
Qed.
End NpcDeepLdIqStage.
