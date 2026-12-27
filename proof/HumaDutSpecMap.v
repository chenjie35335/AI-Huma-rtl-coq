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
Module SpecMap.
Import StateNextMap StateNextFresh.
Definition enable i:=atn [(L 168060 531%nat 611%nat);(L 168270 531%nat 645%nat);(L 168374 531%nat 679%nat);(L 168554 531%nat 713%nat);(L 168746 531%nat 747%nat);(L 168905 531%nat 781%nat);(L 169063 531%nat 815%nat);(L 169224 532%nat 8%nat)] i.
Definition dest i:=atn [(L 256304 863%nat 222%nat);(L 256333 863%nat 251%nat);(L 256362 863%nat 280%nat);(L 256391 863%nat 309%nat);(L 256420 863%nat 338%nat);(L 256449 863%nat 367%nat);(L 256478 863%nat 396%nat);(L 256507 863%nat 425%nat)] i.
Definition next_pin i:=atn [(L 210916 585%nat 102%nat);(L 210954 585%nat 103%nat);(L 210993 585%nat 104%nat);(L 211032 585%nat 105%nat);(L 211073 585%nat 106%nat);(L 211110 585%nat 107%nat);(L 211150 585%nat 108%nat);(L 211189 585%nat 109%nat);(L 211228 585%nat 110%nat);(L 211267 585%nat 111%nat);(L 211306 585%nat 112%nat);(L 211345 585%nat 113%nat);(L 211384 585%nat 114%nat);(L 211423 585%nat 115%nat);(L 211462 585%nat 116%nat);(L 211501 585%nat 117%nat);(L 211540 585%nat 118%nat);(L 211580 585%nat 119%nat);(L 211618 585%nat 120%nat);(L 211658 585%nat 121%nat);(L 211698 585%nat 122%nat);(L 211737 585%nat 123%nat);(L 211776 585%nat 124%nat);(L 211814 585%nat 125%nat);(L 211853 585%nat 126%nat);(L 211893 585%nat 127%nat);(L 211932 585%nat 128%nat);(L 211972 585%nat 129%nat);(L 212011 585%nat 130%nat);(L 212050 585%nat 131%nat);(L 212089 585%nat 132%nat);(L 212129 585%nat 133%nat);(L 212168 585%nat 134%nat)] i.
Definition eqn i r:=if r =? 0 then not5 (op (dest i)) else
 VExprBinOp VBinEq (op (dest i)) (RV.lit 6 r).
Definition request_lane x i:=
 drives (atn (compares x) i) 1 (eqn i (arch x)) /\
 drives (atn (requests x) i) 1 (land (op (enable i)) (op (atn (compares x) i))) /\
 drives (atn (masked x) i) 7 (land (op (origin (port (7-i)))) (spread (tap_expr 1 (sel x i)))).
Definition checked x:=
 List.length (requests x)=8%nat /\ 0<=arch x<33 /\
 all (request_lane x) 8 /\
 drives (inverted x) 8 (VExprUniOp VUniNeg (RV.resize 8 (request x))) /\
 drives (incremented x) 8 (VExprBinOp VBinAdd (op (inverted x)) (RV.lit 8 1)) /\
 drives (lowest x) 8 (land (request x) (op (incremented x))) /\
 drives (active x) 1 (VExprUniOp VUniOr (request x)) /\
 all (combine_step x) 7 /\
 drives (result x) 7 (VExprCond (op (active x)) (op (combined x 7)) (node (oldtag x))).
Definition trace i x:=
 arch x=Z.of_nat i /\ oldtag x=id (MoveTree.slot i) /\
 result x=next_pin i /\ checked x.
Lemma ports i:(i<8)%nat -> atwidth (enable i) 1 /\ atwidth (dest i) 6.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat split;discriminate|]);lia. Qed.
Definition hit st r i:=flag st (id (enable i)) && (word st (id (dest i)) =? r).
Definition grant st r:=find (hit st r) (StateNextStep.newest 8).
Definition fresh_tag st i:=word st (id (origin (port i))).
End SpecMap.
