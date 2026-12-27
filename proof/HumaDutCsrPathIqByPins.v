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
From Huma Require Import HumaDutStateNextFresh HumaDutStateNextInput HumaDutRobMask HumaDutExMulMask.
From Huma Require Import HumaDutStateNextGrant HumaDutWbRobMask.
From Huma Require Import HumaDutStateNextMuxTree HumaDutStateNextOnehot HumaDutStateNextMerge
 HumaDutStateNextMap HumaDutTrapLogic HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutStateNextPriority HumaDutStateNextChoose HumaDutMoveTree.
From Huma Require Import HumaDutSpecZero HumaDutSpecFlush HumaDutSpecTimeline HumaDutSpecCheckpoint
 HumaDutSpecAnchor HumaDutSpecMap HumaDutSpecLast HumaDutWbRobRetained.
From Huma Require Import HumaDutSpecBank0 HumaDutSpecChoose HumaDutSpecRegister HumaDutSpecRestore HumaDutSpecSnapshot HumaDutSpecClock HumaDutMoveSample HumaDutGprPermitPins HumaDutStateNextPriority.
Import StateNextMap MatchTree.
From Huma Require Import HumaDutSpecSavePins.
Import SpecSavePins.
From Huma Require Import HumaDutSpecSaveWires HumaDutSpecSavePort.
From Huma Require HumaStoreChecker.
From Huma Require Import HumaDutResult HumaDutResultCheck HumaDutCsrPathOldLaunch.
From Huma Require Import HumaDutCsrPathWawPins HumaDutCsrPathIqRs1 HumaDutSpecMap HumaDutMoveTree.
From Huma Require Import HumaDutCsrPathIqRawPins.
Module CsrPathIqByPins.
Import StateNextMap StateNextMuxTree MatchTree CsrPathIqRawPins.
Definition ls_rows:=[
 [L 177589 102 230;L 177600 102 231;L 177611 102 232;L 177625 102 233;L 177640 102 234;L 177654 102 235;L 177666 102 236;L 177681 102 237];
 [L 178175 120 273;L 178185 120 274;L 178192 120 275;L 178199 120 276;L 178206 120 277;L 178217 120 278;L 178227 120 279;L 178234 507 116];
 [L 178784 120 346;L 178791 120 347;L 178799 120 348;L 178807 120 349;L 178814 120 350;L 178821 120 351;L 178829 507 138;L 178837 507 119];
 [L 179448 120 379;L 179467 120 380;L 179486 120 381;L 179496 120 382;L 179504 120 383;L 179512 507 157;L 179520 507 141;L 179528 507 122];
 [L 180155 120 397;L 180162 120 398;L 180167 120 399;L 180176 120 400;L 180195 507 173;L 180215 507 160;L 180233 507 144;L 180238 507 125];
 [L 180890 120 412;L 180899 120 413;L 180907 120 414;L 180910 507 186;L 180925 507 176;L 180944 507 163;L 180964 507 147;L 180976 507 128];
 [L 181647 120 424;L 181652 120 425;L 181672 507 196;L 181691 507 189;L 181711 507 179;L 181716 507 166;L 181725 507 150;L 181733 507 131];
 [L 182465 120 433;L 182471 507 203;L 182478 507 199;L 182485 507 192;L 182493 507 182;L 182501 507 169;L 182510 507 153;L 182517 507 134]].
Definition ls i j:=nth j (nth i ls_rows []) StateNextGrant.none.
Definition acc_rows:=[
 [L 177608 106 241;L 177620 110 534;L 177633 117 23;L 177644 120 156;L 177657 122 922;L 177674 128 7;L 177689 130 85];
 [L 178189 123 592;L 178196 129 46;L 178203 130 480;L 178212 132 744;L 178223 134 54;L 178231 156 950;L 178238 509 104];
 [L 178796 123 648;L 178804 129 102;L 178812 130 536;L 178820 132 800;L 178828 134 234;L 178835 509 107;L 178843 511 146];
 [L 179477 123 664;L 179493 129 115;L 179500 130 546;L 179507 132 807;L 179515 509 110;L 179523 511 149;L 179531 513 222];
 [L 180166 123 671;L 180169 129 122;L 180186 130 553;L 180205 509 113;L 180225 511 152;L 180235 513 225;L 180243 517 330];
 [L 180903 123 678;L 180908 129 129;L 180915 509 116;L 180935 511 155;L 180954 513 228;L 180974 517 333;L 180979 519 152];
 [L 181662 123 685;L 181682 509 119;L 181701 511 158;L 181715 513 231;L 181723 517 336;L 181731 519 155;L 181739 521 273];
 [L 182474 509 122;L 182482 511 161;L 182490 513 234;L 182498 517 339;L 182506 519 158;L 182515 521 276;L 182523 523 195]].
Definition acc i j:=nth j (nth i acc_rows []) StateNextGrant.none.
Definition vec_rows:=[
 [L 177536 66 37;L 177529 15 288;L 177528 0 474];
 [L 178153 117 568;L 178149 113 113;L 178145 107 158];
 [L 178762 117 620;L 178760 114 3;L 178755 107 237];
 [L 179420 117 645;L 179416 114 30;L 179412 107 271];
 [L 180122 117 655;L 180117 114 39;L 180110 107 302];
 [L 180855 117 665;L 180850 114 48;L 180843 107 330];
 [L 181624 117 675;L 181618 114 57;L 181611 107 355];
 [L 182418 117 685;L 182408 114 66;L 182398 107 377]].
Definition vec i j:=nth j (nth i vec_rows []) StateNextGrant.none.
Definition pgs:=[0;15;66;102;106;107;110;113;114;117;120;122;123;128;129;130;132;134;156;507;509;511;513;517;519;521;523]%nat.
Definition inv i:=VExprUniOp VUniNeg (RV.resize 8 (expr (bundle i))).
Definition inc8 i:=VExprBinOp VBinAdd (op (vec i 2)) (RV.lit 8 1).
Definition choose i:=VExprBinOp VBinBAnd (expr (bundle i)) (op (vec i 1)).
Definition data i k:=if Nat.ltb (7-k) i then op (StateNextFresh.origin (StateNextFresh.port (7-k))) else RV.lit 7 0.
Definition gate i k:=t (vec i 0) 8 (Z.of_nat k).
Definition leafarg i k:=land (data i k) (spread (tap_expr 1 (gate i k))).
Definition sum i k:=match k with O=>ls i O | S j=>acc i j end.
Definition merge i k:=lor (op (sum i k)) (op (ls i (S k))).
Definition test f i:=
 eq_test f (vec i 2) 8 (inv i) && eq_test f (vec i 1) 8 (inc8 i) && eq_test f (vec i 0) 8 (choose i) &&
 forallb (fun k=>eq_test f (ls i k) 7 (leafarg i k)) (seq 0 8) &&
 forallb (fun k=>eq_test f (acc i k) 7 (merge i k)) (seq 0 7).
Definition keys:=map (fun i=>existsb (Nat.eqb i) pgs) (seq 0 525).
Lemma cert:(let f:=ResultCheck.cache keys in forallb (test f) (seq 0 8))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wires i:(i<8)%nat ->
 drives (vec i 2) 8 (inv i) /\ drives (vec i 1) 8 (inc8 i) /\ drives (vec i 0) 8 (choose i) /\
 (forall k,(k<8)%nat -> drives (ls i k) 7 (leafarg i k)) /\
 (forall k,(k<7)%nat -> drives (acc i k) 7 (merge i k)).
Proof.
 intro I. pose proof cert as V. cbv zeta in V. apply forallb_forall with (x:=i) in V;[|apply in_seq;lia].
 unfold test in V. rewrite !andb_true_iff in V. destruct V as [[[[A B] C] F] G].
 refine (conj (ResultCheck.drives_ok _ _ _ _ A) (conj (ResultCheck.drives_ok _ _ _ _ B)
    (conj (ResultCheck.drives_ok _ _ _ _ C) (conj _ _)))).
 - intros k K. apply forallb_forall with (x:=k) in F;[|apply in_seq;lia]. exact (ResultCheck.drives_ok _ _ _ _ F).
 - intros k K. apply forallb_forall with (x:=k) in G;[|apply in_seq;lia]. exact (ResultCheck.drives_ok _ _ _ _ G).
Qed.
End CsrPathIqByPins.
