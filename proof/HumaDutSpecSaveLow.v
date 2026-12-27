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
Module SpecSaveLow.
Definition terms:=[(Cat (Cat (Cat (Field 1 (MoveSample.pin (L 210879 534%nat 337%nat) 1)) (Field 1 (MoveSample.pin (L 210881 535%nat 3%nat) 1))) (Cat (Field 1 (MoveSample.pin (L 210884 535%nat 37%nat) 1)) (Field 1 (MoveSample.pin (L 210886 535%nat 71%nat) 1)))) (Cat (Cat (Field 1 (MoveSample.pin (L 210888 535%nat 105%nat) 1)) (Field 1 (MoveSample.pin (L 210890 535%nat 139%nat) 1))) (Cat (Field 1 (MoveSample.pin (L 210892 535%nat 173%nat) 1)) (Field 1 (MoveSample.pin (L 210894 535%nat 207%nat) 1)))));
(Cat (Cat (Cat (Field 1 (MoveSample.pin (L 210879 534%nat 337%nat) 1)) (Field 1 (MoveSample.pin (L 210881 535%nat 3%nat) 1))) (Cat (Field 1 (MoveSample.pin (L 210884 535%nat 37%nat) 1)) (Field 1 (MoveSample.pin (L 210886 535%nat 71%nat) 1)))) (Cat (Cat (Field 1 (MoveSample.pin (L 210888 535%nat 105%nat) 1)) (Field 1 (MoveSample.pin (L 210890 535%nat 139%nat) 1))) (Cat (Field 1 (MoveSample.pin (L 210892 535%nat 173%nat) 1)) (Zero 1))));
(Cat (Cat (Field 1 (MoveSample.pin (L 210879 534%nat 337%nat) 1)) (Cat (Field 1 (MoveSample.pin (L 210881 535%nat 3%nat) 1)) (Field 1 (MoveSample.pin (L 210884 535%nat 37%nat) 1)))) (Cat (Cat (Field 1 (MoveSample.pin (L 210886 535%nat 71%nat) 1)) (Field 1 (MoveSample.pin (L 210888 535%nat 105%nat) 1))) (Cat (Field 1 (MoveSample.pin (L 210890 535%nat 139%nat) 1)) (Zero 2))));
(Cat (Cat (Field 1 (MoveSample.pin (L 210879 534%nat 337%nat) 1)) (Field 1 (MoveSample.pin (L 210881 535%nat 3%nat) 1))) (Cat (Cat (Field 1 (MoveSample.pin (L 210884 535%nat 37%nat) 1)) (Field 1 (MoveSample.pin (L 210886 535%nat 71%nat) 1))) (Cat (Field 1 (MoveSample.pin (L 210888 535%nat 105%nat) 1)) (Zero 3))));
(Cat (Field 1 (MoveSample.pin (L 210879 534%nat 337%nat) 1)) (Cat (Cat (Field 1 (MoveSample.pin (L 210881 535%nat 3%nat) 1)) (Field 1 (MoveSample.pin (L 210884 535%nat 37%nat) 1))) (Cat (Field 1 (MoveSample.pin (L 210886 535%nat 71%nat) 1)) (Zero 4))));
(Cat (Cat (Field 1 (MoveSample.pin (L 210879 534%nat 337%nat) 1)) (Field 1 (MoveSample.pin (L 210881 535%nat 3%nat) 1))) (Cat (Field 1 (MoveSample.pin (L 210884 535%nat 37%nat) 1)) (Zero 5)));
(Cat (Field 1 (MoveSample.pin (L 210879 534%nat 337%nat) 1)) (Cat (Field 1 (MoveSample.pin (L 210881 535%nat 3%nat) 1)) (Zero 6)));
(Cat (Field 1 (MoveSample.pin (L 210879 534%nat 337%nat) 1)) (Zero 7))].
Definition gates:=[(L 210899 538%nat 24%nat);(L 210100 537%nat 550%nat);(L 209337 537%nat 484%nat);(L 208577 537%nat 418%nat);(L 207829 537%nat 352%nat);(L 207065 537%nat 286%nat);(L 206321 537%nat 220%nat);(L 205615 537%nat 154%nat)].
Definition tags:=[(L 210914 579%nat 876%nat);(L 210116 579%nat 843%nat);(L 209353 579%nat 810%nat);(L 208593 579%nat 777%nat);(L 207846 579%nat 744%nat);(L 207081 579%nat 711%nat);(L 206336 579%nat 678%nat);(L 205630 579%nat 645%nat)].
Definition term i:=nth i terms (Zero 8).
Definition reqs:=requests (hd (Path 0 0 [] [] (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) [] [] (L 0 0 0)) spec_rows0).
Fixpoint only tr:=match tr with
| Field _ x=>existsb (fun i=>key x =? id (atn reqs i)) (seq 0 8)
| Zero _=>true
| Cat a b=>only a && only b end.
Lemma wires i:(i<8)%nat -> well (term i) /\ only (term i)=true /\ width_of_tree (term i)=8 /\
 drives (atn gates i) 1 (VExprUniOp VUniOr (expr (term i))) /\ atwidth (atn tags i) 7 /\
 drives (low i) 7 (VExprCond (op (atn gates i)) (op (atn tags i)) (node 256567)).
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma clear st tr: well tr -> only tr=true ->
 (forall i,(i<8)%nat -> word st (id (atn reqs i))=0) -> contents st tr=0.
Proof.
 induction tr;cbn [well only contents];intros W A K.
 - apply existsb_exists in A as [i [I E]]. apply in_seq in I. apply Z.eqb_eq in E.
   unfold pick. rewrite E,K by lia. destruct (offset src);[|reflexivity].
   unfold bitSlice. rewrite Z.shiftr_0_l,Z.land_0_l. reflexivity.
 - reflexivity.
 - destruct W as (X&Y&_). apply andb_true_iff in A as [B C].
   rewrite (IHtr1 X B K),(IHtr2 Y C K). unfold parts.
   rewrite !Z.mod_0_l,Z.shiftl_0_l by (apply Z.pow_nonzero;pose proof (positive _ X);pose proof (positive _ Y);lia). reflexivity.
Qed.
End SpecSaveLow.
