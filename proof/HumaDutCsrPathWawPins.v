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
Module CsrPathWawPins.
Import StateNextMap StateNextMuxTree MatchTree.
Definition hit_rows:=[
 [];
 [L 177788 102 752];
 [L 178439 102 755;L 178476 102 791];
 [L 179061 102 758;L 179122 102 794;L 179161 103 29];
 [L 179732 102 761;L 179783 102 797;L 179828 103 32;L 179885 103 62];
 [L 180428 102 764;L 180480 103 2;L 180531 103 35;L 180591 103 65;L 180631 103 92];
 [L 181163 102 767;L 181214 103 5;L 181267 103 38;L 181320 103 68;L 181369 103 95;L 181405 103 119];
 [L 181937 102 770;L 181983 103 8;L 182023 103 41;L 182091 103 71;L 182126 103 98;L 182162 103 122;L 182198 103 143]].
Definition hit i j:=nth j (nth i hit_rows []) StateNextGrant.none.
Definition cmp_rows:=[
 [];
 [L 177781 2 437];
 [L 178436 2 652;L 178473 2 653];
 [L 179056 2 873;L 179112 2 874;L 179155 2 875];
 [L 179727 2 1100;L 179778 2 1101;L 179818 2 1102;L 179883 2 1103];
 [L 180422 2 1333;L 180473 2 1334;L 180527 2 1335;L 180582 2 1336;L 180628 2 1337];
 [L 181161 3 172;L 181210 3 173;L 181263 3 174;L 181310 3 175;L 181364 3 176;L 181399 3 177];
 [L 181926 3 417;L 181976 3 418;L 182022 3 419;L 182088 3 420;L 182125 3 421;L 182157 3 422;L 182191 3 423]].
Definition cmp i j:=nth j (nth i cmp_rows []) StateNextGrant.none.
Definition ls_rows:=[
 [L 177589 102 230;L 177600 102 231;L 177611 102 232;L 177625 102 233;L 177640 102 234;L 177654 102 235;L 177666 102 236;L 177681 102 237];
 [L 178044 120 266;L 178050 120 267;L 178057 120 268;L 178064 120 269;L 178077 120 270;L 178085 120 271;L 178092 120 272;L 178099 507 115];
 [L 178611 120 340;L 178620 120 341;L 178626 120 342;L 178638 120 343;L 178651 120 344;L 178663 120 345;L 178676 507 137;L 178684 507 118];
 [L 179295 120 374;L 179306 120 375;L 179309 120 376;L 179312 120 377;L 179315 120 378;L 179326 507 156;L 179341 507 140;L 179355 507 121];
 [L 180007 120 393;L 180013 120 394;L 180021 120 395;L 180029 120 396;L 180038 507 172;L 180048 507 159;L 180052 507 143;L 180054 507 124];
 [L 180740 120 409;L 180750 120 410;L 180758 120 411;L 180765 507 185;L 180772 507 175;L 180783 507 162;L 180789 507 146;L 180792 507 127];
 [L 181501 120 422;L 181508 120 423;L 181517 507 195;L 181527 507 188;L 181530 507 178;L 181533 507 165;L 181537 507 149;L 181549 507 130];
 [L 182276 120 432;L 182283 507 202;L 182296 507 198;L 182311 507 191;L 182321 507 181;L 182327 507 168;L 182339 507 152;L 182351 507 133]].
Definition ls i j:=nth j (nth i ls_rows []) StateNextGrant.none.
Definition acc_rows:=[
 [L 177608 106 241;L 177620 110 534;L 177633 117 23;L 177644 120 156;L 177657 122 922;L 177674 128 7;L 177689 130 85];
 [L 178054 123 591;L 178061 129 45;L 178071 130 479;L 178082 132 743;L 178089 134 53;L 178096 156 949;L 178103 509 103];
 [L 178623 123 647;L 178631 129 101;L 178644 130 535;L 178656 132 799;L 178668 134 233;L 178680 509 106;L 178689 511 145];
 [L 179307 123 663;L 179311 129 114;L 179313 130 545;L 179320 132 806;L 179333 509 109;L 179350 511 148;L 179358 513 221];
 [L 180020 123 670;L 180027 129 121;L 180035 130 552;L 180046 509 112;L 180050 511 151;L 180053 513 224;L 180055 517 329];
 [L 180752 123 677;L 180760 129 128;L 180768 509 115;L 180777 511 154;L 180787 513 227;L 180791 517 332;L 180793 519 151];
 [L 181511 123 684;L 181523 509 118;L 181529 511 157;L 181532 513 230;L 181534 517 335;L 181543 519 154;L 181556 521 272];
 [L 182289 509 121;L 182304 511 160;L 182316 513 233;L 182324 517 338;L 182332 519 157;L 182345 521 275;L 182356 523 194]].
Definition acc i j:=nth j (nth i acc_rows []) StateNextGrant.none.
Definition vec_rows:=[
 [L 177536 66 37;L 177529 15 288;L 177528 0 474];
 [L 178018 117 567;L 178014 113 112;L 178011 107 156];
 [L 178578 117 619;L 178577 114 2;L 178576 107 235];
 [L 179271 117 644;L 179265 114 29;L 179259 107 269];
 [L 179981 117 654;L 179976 114 38;L 179970 107 300];
 [L 180716 117 664;L 180710 114 47;L 180703 107 328];
 [L 181476 117 674;L 181470 114 56;L 181469 107 353];
 [L 182263 117 684;L 182258 114 65;L 182255 107 375]].
Definition vec i j:=nth j (nth i vec_rows []) StateNextGrant.none.
Definition producers:=[L 177258 67 433;L 177267 67 453;L 177274 67 473;L 177285 67 493;L 177291 67 513;L 177303 67 533;L 177309 67 553].
Definition producer i:=nth i producers StateNextGrant.none.
Definition buses:=[
 (Zero 8);
 (Cat (Field 1 (MoveSample.pin (L 177788 102 752) 1)) (Zero 7));
 (Cat (Field 1 (MoveSample.pin (L 178439 102 755) 1)) (Cat (Field 1 (MoveSample.pin (L 178476 102 791) 1)) (Zero 6)));
 (Cat (Cat (Field 1 (MoveSample.pin (L 179061 102 758) 1)) (Field 1 (MoveSample.pin (L 179122 102 794) 1))) (Cat (Field 1 (MoveSample.pin (L 179161 103 29) 1)) (Zero 5)));
 (Cat (Field 1 (MoveSample.pin (L 179732 102 761) 1)) (Cat (Cat (Field 1 (MoveSample.pin (L 179783 102 797) 1)) (Field 1 (MoveSample.pin (L 179828 103 32) 1))) (Cat (Field 1 (MoveSample.pin (L 179885 103 62) 1)) (Zero 4))));
 (Cat (Cat (Field 1 (MoveSample.pin (L 180428 102 764) 1)) (Field 1 (MoveSample.pin (L 180480 103 2) 1))) (Cat (Cat (Field 1 (MoveSample.pin (L 180531 103 35) 1)) (Field 1 (MoveSample.pin (L 180591 103 65) 1))) (Cat (Field 1 (MoveSample.pin (L 180631 103 92) 1)) (Zero 3))));
 (Cat (Cat (Field 1 (MoveSample.pin (L 181163 102 767) 1)) (Cat (Field 1 (MoveSample.pin (L 181214 103 5) 1)) (Field 1 (MoveSample.pin (L 181267 103 38) 1)))) (Cat (Cat (Field 1 (MoveSample.pin (L 181320 103 68) 1)) (Field 1 (MoveSample.pin (L 181369 103 95) 1))) (Cat (Field 1 (MoveSample.pin (L 181405 103 119) 1)) (Zero 2))));
 (Cat (Cat (Cat (Field 1 (MoveSample.pin (L 181937 102 770) 1)) (Field 1 (MoveSample.pin (L 181983 103 8) 1))) (Cat (Field 1 (MoveSample.pin (L 182023 103 41) 1)) (Field 1 (MoveSample.pin (L 182091 103 71) 1)))) (Cat (Cat (Field 1 (MoveSample.pin (L 182126 103 98) 1)) (Field 1 (MoveSample.pin (L 182162 103 122) 1))) (Cat (Field 1 (MoveSample.pin (L 182198 103 143) 1)) (Zero 1))))].
Definition bundle i:=nth i buses (Zero 8).
Definition control i:=CsrPathOldLaunch.pin i 2.
Definition signal i:=CsrPathOldLaunch.pin i 3.
Definition claim i j:=VExprBinOp VBinBAnd (op (producer j)) (op (cmp i j)).
Definition inv i:=VExprUniOp VUniNeg (RV.resize 8 (expr (bundle i))).
Definition inc8 i:=VExprBinOp VBinAdd (op (vec i 2)) (RV.lit 8 1).
Definition choose i:=VExprBinOp VBinBAnd (expr (bundle i)) (op (vec i 1)).
Definition any i:=VExprUniOp VUniOr (expr (bundle i)).
Definition data i k:=if Nat.ltb (7-k) i then op (StateNextFresh.origin (StateNextFresh.port (7-k))) else RV.lit 7 0.
Definition gate i k:=t (vec i 0) 8 (Z.of_nat k).
Definition leafarg i k:=land (data i k) (spread (tap_expr 1 (gate i k))).
Definition sum i k:=match k with O=>ls i O | S j=>acc i j end.
Definition merge i k:=lor (op (sum i k)) (op (ls i (S k))).
Definition cvt l:=Result.P (id l) (ReadZero.page l) (idx l).
Definition eq_test f l:=ResultCheck.drives_b f (cvt l).
Definition test f i:=
 eq_test f (vec i 2) 8 (inv i) && eq_test f (vec i 1) 8 (inc8 i) &&
 eq_test f (vec i 0) 8 (choose i) && eq_test f (control i) 1 (any i) &&
 forallb (fun j=>eq_test f (hit i j) 1 (claim i j) && ResultCheck.atw_b f (cvt (cmp i j)) 1) (seq 0 i) &&
 forallb (fun k=>eq_test f (ls i k) 7 (leafarg i k)) (seq 0 8) &&
 forallb (fun k=>eq_test f (acc i k) 7 (merge i k)) (seq 0 7).
Definition ps:=[0;2;3;15;66;102;103;106;107;110;113;114;117;120;122;123;128;129;130;132;134;156;507;509;511;513;517;519;521;523]%nat.
Definition mask:=map (fun i=>existsb (Nat.eqb i) ps) (seq 0 524).
Lemma cert:(let f:=ResultCheck.cache mask in forallb (test f) (seq 0 8))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wires i:(i<8)%nat ->
 drives (vec i 2) 8 (inv i) /\ drives (vec i 1) 8 (inc8 i) /\
 drives (vec i 0) 8 (choose i) /\ drives (control i) 1 (any i) /\
 (forall j,(j<i)%nat -> drives (hit i j) 1 (claim i j) /\ atwidth (cmp i j) 1) /\
 (forall k,(k<8)%nat -> drives (ls i k) 7 (leafarg i k)) /\
 (forall k,(k<7)%nat -> drives (acc i k) 7 (merge i k)).
Proof.
 intro I. pose proof cert as V. cbv zeta in V. apply forallb_forall with (x:=i) in V;[|apply in_seq;lia].
 unfold test in V. rewrite !andb_true_iff in V. destruct V as [[[[[[A B] C] D] E] F] G].
 refine (conj (ResultCheck.drives_ok _ _ _ _ A) (conj (ResultCheck.drives_ok _ _ _ _ B)
    (conj (ResultCheck.drives_ok _ _ _ _ C) (conj (ResultCheck.drives_ok _ _ _ _ D) (conj _ (conj _ _)))))).
 - intros j J. apply forallb_forall with (x:=j) in E;[|apply in_seq;lia].
   apply andb_true_iff in E as [U W]. exact (conj (ResultCheck.drives_ok _ _ _ _ U) (ResultCheck.atw_ok _ _ _ W)).
 - intros k K. apply forallb_forall with (x:=k) in F;[|apply in_seq;lia]. exact (ResultCheck.drives_ok _ _ _ _ F).
 - intros k K. apply forallb_forall with (x:=k) in G;[|apply in_seq;lia]. exact (ResultCheck.drives_ok _ _ _ _ G).
Qed.
End CsrPathWawPins.
