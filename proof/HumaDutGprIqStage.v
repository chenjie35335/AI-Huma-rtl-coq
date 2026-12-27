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
From Huma Require Import HumaDutGprIqLayout HumaDutGprIqWrite HumaDutStqFastTypeAmoCond.
Module GprIqStage.
Import MatchTree MatchExtract GprIqMask GprIqLayout GprIqWrite WbRobMask.
Record item:=Item {we:link; source:link; flags32:link; dst:link}.
Definition entries:=[
 Item (L 17260 768 699) (L 17284 776 15) (L 17313 777 368) (L 360003 778 627);
 Item (L 17334 768 704) (L 17358 776 20) (L 17387 777 373) (L 359971 778 629);
 Item (L 17407 768 709) (L 17432 776 25) (L 17461 777 378) (L 359935 778 631);
 Item (L 17482 768 714) (L 17507 776 30) (L 17536 777 383) (L 359914 778 633);
 Item (L 17556 768 719) (L 17581 776 35) (L 17610 777 388) (L 359845 778 635);
 Item (L 17630 769 4) (L 17654 776 40) (L 17683 777 393) (L 359830 778 637);
 Item (L 17705 769 9) (L 17729 776 45) (L 17758 777 398) (L 359814 778 639);
 Item (L 17779 769 14) (L 17803 776 50) (L 17832 777 403) (L 359800 778 641);
 Item (L 17853 769 19) (L 17877 776 55) (L 17906 777 408) (L 359385 778 643);
 Item (L 17926 769 24) (L 17951 776 60) (L 17980 777 413) (L 359091 778 645);
 Item (L 18001 769 29) (L 18025 776 65) (L 18054 777 418) (L 358799 778 647);
 Item (L 18076 769 34) (L 18100 776 70) (L 18129 777 423) (L 358751 778 649);
 Item (L 18149 769 39) (L 18173 776 75) (L 18202 777 428) (L 358741 778 651);
 Item (L 18223 769 44) (L 18247 776 80) (L 18276 777 433) (L 358720 778 653);
 Item (L 18296 769 49) (L 18321 776 85) (L 18350 777 438) (L 358481 778 655);
 Item (L 18370 770 4) (L 18394 776 90) (L 18423 777 443) (L 358412 778 657);
 Item (L 18444 770 9) (L 18468 776 95) (L 18497 777 448) (L 358323 778 659);
 Item (L 18517 770 14) (L 18542 776 100) (L 18571 777 453) (L 358300 778 661);
 Item (L 18592 770 19) (L 18617 776 105) (L 18646 777 458) (L 358287 778 663);
 Item (L 18667 770 24) (L 18692 776 110) (L 18721 777 463) (L 358044 778 665);
 Item (L 18741 770 29) (L 18765 776 115) (L 18794 777 468) (L 357993 778 667);
 Item (L 18815 770 34) (L 18839 776 120) (L 18868 777 473) (L 357900 778 669);
 Item (L 18891 770 39) (L 18915 776 125) (L 18945 777 478) (L 357866 778 671);
 Item (L 18967 770 44) (L 18992 776 130) (L 19021 777 483) (L 357859 778 673);
 Item (L 19042 770 49) (L 19067 776 135) (L 19097 777 488) (L 357695 778 675);
 Item (L 19118 771 4) (L 19142 776 140) (L 19173 777 493) (L 357585 778 677);
 Item (L 19194 771 9) (L 19219 776 145) (L 19249 777 498) (L 357502 778 679);
 Item (L 19271 771 14) (L 19295 776 150) (L 19325 777 503) (L 357454 778 681);
 Item (L 19346 771 19) (L 19371 776 155) (L 19399 777 508) (L 357443 778 683);
 Item (L 19420 771 24) (L 19445 776 160) (L 19474 777 513) (L 357422 778 685);
 Item (L 19495 771 29) (L 19520 776 165) (L 19549 777 518) (L 357198 778 687);
 Item (L 19570 771 34) (L 19594 776 170) (L 19623 777 523) (L 357129 778 689);
 Item (L 19644 771 39) (L 19668 776 175) (L 19697 777 528) (L 357046 778 691);
 Item (L 19718 771 44) (L 19742 776 180) (L 19771 777 533) (L 357025 778 693);
 Item (L 19793 771 49) (L 19817 776 185) (L 19846 777 538) (L 357014 778 695);
 Item (L 19866 772 4) (L 19890 776 190) (L 19919 777 543) (L 356790 778 697);
 Item (L 19940 772 9) (L 19964 776 195) (L 19994 777 548) (L 356734 778 699);
 Item (L 20015 772 14) (L 20039 776 200) (L 20069 777 553) (L 356640 778 701);
 Item (L 20089 772 19) (L 20113 776 205) (L 20142 777 558) (L 356602 778 703);
 Item (L 20163 772 24) (L 20187 776 210) (L 20216 777 563) (L 356592 778 705);
 Item (L 20236 772 29) (L 20262 776 215) (L 20291 777 568) (L 356407 778 707);
 Item (L 20312 772 34) (L 20337 776 220) (L 20366 777 573) (L 356285 778 709);
 Item (L 20387 772 39) (L 20411 776 225) (L 20440 777 578) (L 356201 778 711);
 Item (L 20460 772 44) (L 20484 776 230) (L 20513 777 583) (L 356154 778 713);
 Item (L 20534 772 49) (L 20558 776 235) (L 20587 777 588) (L 356142 778 715);
 Item (L 20607 773 4) (L 20631 776 240) (L 20660 777 593) (L 356121 778 717);
 Item (L 20681 773 9) (L 20705 776 245) (L 20734 777 598) (L 355884 778 719);
 Item (L 20755 773 14) (L 20779 776 250) (L 20808 777 603) (L 355811 778 721);
 Item (L 20829 773 19) (L 20853 776 255) (L 20883 777 608) (L 355721 778 723);
 Item (L 20904 773 24) (L 20929 776 260) (L 20961 777 613) (L 355697 778 725);
 Item (L 20982 773 29) (L 21006 776 265) (L 21036 777 618) (L 355685 778 727);
 Item (L 21057 773 34) (L 21082 776 270) (L 21111 777 623) (L 355441 778 729);
 Item (L 21133 773 39) (L 21158 776 275) (L 21188 777 628) (L 355386 778 731);
 Item (L 21209 773 44) (L 21235 776 280) (L 21264 777 633) (L 355284 778 733);
 Item (L 21285 773 49) (L 21310 776 285) (L 21340 777 638) (L 355247 778 735);
 Item (L 21361 774 4) (L 21385 776 290) (L 21415 777 643) (L 355238 778 737);
 Item (L 21436 774 9) (L 21460 776 295) (L 21489 777 648) (L 355048 778 739);
 Item (L 21511 774 14) (L 21535 776 300) (L 21564 777 653) (L 354932 778 741);
 Item (L 21584 774 19) (L 21608 776 305) (L 21637 777 658) (L 354847 778 743);
 Item (L 21659 774 24) (L 21683 776 310) (L 21712 777 663) (L 354801 778 745);
 Item (L 21733 774 29) (L 21757 776 315) (L 21786 777 668) (L 354789 778 747);
 Item (L 21808 774 34) (L 21832 777 0) (L 21861 777 673) (L 354768 778 749);
 Item (L 21882 774 39) (L 21906 777 5) (L 21935 777 678) (L 354530 778 751);
 Item (L 21955 774 44) (L 21979 777 10) (L 22009 777 683) (L 354457 778 753)].
Definition cell i:=nth i entries (Item (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0)).
Definition fresh i:=GprIqMask.top (GprIqWrite.route i).
Definition merged_bus a:=
 Cat (Field 95 (t (source a) 165 70))
   (Cat (Field 32 (GprIqLayout.full (flags32 a) 32)) (Field 38 (t (source a) 165 0))).
Definition active st i:=flag st (id (we (cell i))).
Definition ps:list nat:=[768;769;770;771;772;773;774;775;776;777;778]%nat.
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
 cbn [merged_bus well width_of_tree proper t GprIqLayout.full offset size].
 pose proof (GprPositiveMask.width _ _ _ C) as Z.
 repeat apply conj;first [exact W|exact Z|cbn [t GprIqLayout.full offset size];lia].
Qed.
End GprIqStage.
