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
From Huma Require Import HumaDutGprOriginCommit HumaDutSqNextReplay HumaDutSqNextDispatch
 HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutMatchPipeEdge HumaDutMatchRoutes HumaDutMatchPath
 HumaDutMatchMux HumaDutMatchReplay HumaDutWbRobRest HumaDutWbRobCapture HumaDutStq
 HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutSqNextControl HumaDutSqNextPermit HumaDutMemReadyPermit
 HumaDutStqFastTypeOpen HumaDutStqFastTypeScPath HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins
 HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace HumaDutReadRoute.
From Huma Require Import HumaDutSqCursor HumaDutStqUpdate HumaDutSqNextCert HumaDutStqDataForward HumaDutArbMarks HumaDutStqDataPath HumaDutRobDoneTally.
Import Stq StqWrite.
From Huma Require Import HumaDutStqFastTypeQSend HumaDutStqFastTypeQOrigin HumaDutStqFastTypeQLink HumaDutStqFastTypeQRank HumaDutStqFastTypeQGrant HumaDutStqFastTypeQCursor HumaDutLdOwnerClass HumaDutRobDoneOffers.
Module StqFastTypeQDecoded.
Import StqFastTypeQSend StqFastTypeQRank StqUpdate.
Definition kindpin i:=nth i [(Pin 235518 848 877);(Pin 235553 848 912);(Pin 235588 848 947);(Pin 235623 848 982);(Pin 235658 848 1017);(Pin 235693 848 1052);(Pin 235728 848 1087);(Pin 235763 848 1122)] (Pin 0 0 0).
Definition six i:=nth i [(Pin 219866 2 401);(Pin 219907 2 616);(Pin 219948 2 837);(Pin 219988 2 1064);(Pin 220029 2 1297);(Pin 220070 3 136);(Pin 220111 3 381);(Pin 220152 3 629)] (Pin 0 0 0).
Definition atomic i:=nth i [(Pin 219868 17 346);(Pin 219909 18 36);(Pin 219950 18 144);(Pin 219991 19 45);(Pin 220031 19 153);(Pin 220072 20 60);(Pin 220113 20 168);(Pin 220154 21 73)] (Pin 0 0 0).
Definition mode i:=nth i [(Pin 220350 102 785);(Pin 220378 103 23);(Pin 220407 103 56);(Pin 220435 103 86);(Pin 220464 103 113);(Pin 220492 103 137);(Pin 220521 103 158);(Pin 220550 103 173)] (Pin 0 0 0).
Definition load i:=nth i [(Pin 219865 67 449);(Pin 219906 67 469);(Pin 219947 67 489);(Pin 219987 67 509);(Pin 220028 67 529);(Pin 220069 67 549);(Pin 220110 67 569);(Pin 220151 67 587)] (Pin 0 0 0).
Definition addr i:=nth i [(Pin 220349 129 19);(Pin 220377 156 967);(Pin 220405 156 970);(Pin 220434 156 973);(Pin 220463 156 976);(Pin 220491 156 979);(Pin 220520 156 982);(Pin 220549 156 985)] (Pin 0 0 0).
Definition sum i:=nth i [(Pin 220342 123 537);(Pin 220370 134 155);(Pin 220399 134 158);(Pin 220428 134 161);(Pin 220457 134 164);(Pin 220484 134 167);(Pin 220513 134 170);(Pin 220542 134 173)] (Pin 0 0 0).
Definition lhs := join 7 6 (RV.lit 1 0) (node 158359).
Definition rhs i := join 7 4 (RV.lit 3 0) (ref (acc i 7)).
Definition valid i :=
 at_pin (kindpin i) 5 /\ at_pin (atomic i) 1 /\ at_pin (load i) 1 /\
 drives (six i) 1 (VExprBinOp VBinEq (ref (kindpin i)) (RV.lit 5 6)) /\
 drives (store i) 1 (VExprBinOp VBinLOr (ref (six i)) (ref (atomic i))) /\
 drives (mode i) 1 (VExprBinOp VBinLOr (ref (load i)) (ref (store i))) /\
 drives (sum i) 7 (VExprBinOp VBinAdd lhs (rhs i)) /\
 drives (addr i) 6 (VExprCond (ref (mode i)) (slice (sum i) 7 0 6) (RV.lit 6 0)).
Lemma checked i : (i<8)%nat -> valid i.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor|]);lia. Qed.
Lemma links st i : (i<8)%nat ->
 StqFastTypeQOrigin.kind st i = word st (id (kindpin i)) /\
 StqFastTypeQLink.lane st i = word st (id (addr i)).
Proof. intro I. do 8 (destruct i;[split;reflexivity|]);lia. Qed.
Theorem decoded d st i : observed d st -> RobEnqueue.active st i -> StqFastTypeQOrigin.kind st i=6 ->
 req st i=true /\ PhysicalGuard.read d st (id (mode i)) true.
Proof.
 intros H A K. pose proof (proj1 A) as I.
 destruct (checked i I) as (T&U&V&E&R&M&_).
 rewrite (proj1 (links _ _ I)) in K.
 pose proof (LdOwnerClass.eq5 d st H _ _ 6 T ltac:(lia) E) as X. rewrite K in X.
 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ R X (flagbit _ _ H _ U)) as Y.
 split.
 - unfold req. rewrite <- (proj2 (proj2 (proj2 (StqFastTypeQGrant.links i I)))).
   rewrite (wanted d st H i I),(proj1 (proj1 (RobOffers.eligible d st H i I (proj2 A)))).
   exact (ReadRoute.bit_value _ _ _ _ Y).
 - pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ M (flagbit _ _ H _ V) Y) as Z0.
   destruct (flag_of st (load i));exact Z0.
Qed.
End StqFastTypeQDecoded.
