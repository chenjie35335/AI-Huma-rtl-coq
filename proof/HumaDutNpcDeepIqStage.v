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
From Huma Require Import HumaDutNpcDeepIqLayout HumaDutNpcDeepIqWrite HumaDutStqFastTypeAmoCond.
Module NpcDeepIqStage.
Import MatchTree MatchExtract GprIqMask NpcDeepIqLayout NpcDeepIqWrite WbRobMask.
Record item:=Item {we:link; source:link; flags32:link; dst:link}.
Definition entries:=[
 Item (L 32813 642 855) (L 32833 762 762) (L 32862 764 634) (L 339630 765 684);
 Item (L 32873 642 856) (L 32893 762 763) (L 32922 764 636) (L 339264 765 686);
 Item (L 32933 642 857) (L 32953 762 764) (L 32982 764 638) (L 339070 765 688);
 Item (L 32992 642 858) (L 33012 762 765) (L 33041 764 640) (L 336424 765 690);
 Item (L 33053 642 859) (L 33073 762 766) (L 33103 764 642) (L 335328 765 692);
 Item (L 33115 642 860) (L 33135 762 767) (L 33165 764 644) (L 334687 765 694);
 Item (L 33176 642 861) (L 33196 762 768) (L 33226 764 646) (L 334292 765 696);
 Item (L 33237 642 862) (L 33258 762 769) (L 33287 764 648) (L 334058 765 698);
 Item (L 33299 642 863) (L 33320 762 770) (L 33349 764 650) (L 333921 765 700);
 Item (L 33361 642 864) (L 33382 762 771) (L 33411 764 652) (L 331233 765 702);
 Item (L 33422 642 865) (L 33443 762 772) (L 33472 764 654) (L 330598 765 704);
 Item (L 33483 642 866) (L 33503 762 773) (L 33532 764 656) (L 329703 765 706);
 Item (L 33544 642 867) (L 33564 762 774) (L 33594 764 658) (L 329376 765 708);
 Item (L 33604 642 868) (L 33624 762 775) (L 33653 764 660) (L 329194 765 710);
 Item (L 33664 642 869) (L 33684 762 776) (L 33713 764 662) (L 325909 765 712);
 Item (L 33723 642 870) (L 33743 762 777) (L 33772 764 664) (L 325156 765 714);
 Item (L 33782 642 871) (L 33802 762 778) (L 33831 764 666) (L 324210 765 716);
 Item (L 33842 642 872) (L 33862 762 779) (L 33891 764 668) (L 323867 765 718);
 Item (L 33901 642 873) (L 33921 762 780) (L 33950 764 670) (L 323676 765 720);
 Item (L 33961 642 874) (L 33981 762 781) (L 34011 764 672) (L 321065 765 722);
 Item (L 34021 642 875) (L 34041 762 782) (L 34071 765 0) (L 319643 765 724);
 Item (L 34081 642 876) (L 34101 762 783) (L 34131 765 2) (L 318798 765 726);
 Item (L 34142 642 877) (L 34162 762 784) (L 34191 765 4) (L 318385 765 728);
 Item (L 34201 642 878) (L 34221 762 785) (L 34250 765 6) (L 318142 765 730);
 Item (L 34261 642 879) (L 34281 762 786) (L 34311 765 8) (L 317959 765 732);
 Item (L 34321 642 880) (L 34341 762 787) (L 34371 765 10) (L 314347 765 734);
 Item (L 34381 642 881) (L 34401 762 788) (L 34430 765 12) (L 313706 765 736);
 Item (L 34441 642 882) (L 34461 762 789) (L 34490 765 14) (L 312839 765 738);
 Item (L 34500 642 883) (L 34521 763 0) (L 34550 765 16) (L 312523 765 740);
 Item (L 34561 642 884) (L 34582 763 1) (L 34611 765 18) (L 312342 765 742);
 Item (L 34621 642 885) (L 34641 763 2) (L 34671 765 20) (L 309022 765 744);
 Item (L 34682 642 886) (L 34702 763 3) (L 34732 765 22) (L 308224 765 746)].
Definition cell i:=nth i entries (Item (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0)).
Definition fresh i:=GprIqMask.top (NpcDeepIqWrite.route i).
Definition merged_bus a:=
 Cat (Field 95 (t (source a) 165 70))
   (Cat (Field 32 (NpcDeepIqLayout.full (flags32 a) 32)) (Field 38 (t (source a) 165 0))).
Definition active st i:=flag st (id (we (cell i))).
Definition ps:=[642;756;762;763;764;765]%nat.
Definition check f i:=let a:=cell i in
 shape_b f (we a) 1 && shape_b f (fresh i) 165 && shape_b f (flags32 a) 32 &&
 StqFastTypeAmoCond.wired f (source a) (op (we a)) (op (fresh i)) (expr (stored i)) &&
 StqFastTypeAmoCond.wired f (dst a) (node 2) (expr (merged_bus a)) (RV.lit 165 0).
Lemma certificate: let f:=cache ps in forallb (check f) (seq 0 32)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma verified i : (i<32)%nat -> let a:=cell i in
 atwidth (we a) 1 /\ atwidth (fresh i) 165 /\
 drives (source a) 165 (VExprCond (op (we a)) (op (fresh i)) (expr (stored i))) /\
 drives (dst a) 165 (VExprCond (node 2) (expr (merged_bus a)) (RV.lit 165 0)) /\
 well (merged_bus a).
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) certificate i (proj2 (in_seq 32 0 i) ltac:(lia))) as D.
 unfold check in D. cbv zeta in D |- *. rewrite !andb_true_iff in D.
 destruct D as [[[[A B] C] E] F].
 pose proof (StqFastTypeAmoCond.mux _ _ _ _ _ E) as R.
 pose proof (width_of _ _ _ R) as W.
 refine (conj (GprPositiveMask.width _ _ _ A) (conj (GprPositiveMask.width _ _ _ B)
    (conj R (conj (StqFastTypeAmoCond.mux _ _ _ _ _ F) _)))).
 cbn [merged_bus well width_of_tree proper t NpcDeepIqLayout.full offset size].
 pose proof (GprPositiveMask.width _ _ _ C) as Z.
 repeat apply conj;first [exact W|exact Z|cbn [t NpcDeepIqLayout.full offset size];lia].
Qed.
End NpcDeepIqStage.
