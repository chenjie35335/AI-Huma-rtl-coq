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
From Huma Require Import HumaDutCsrPathWawPins HumaDutStateNextExclusive.
From Huma Require Import HumaDutCsrPathWawSelect HumaDutCsrPathIqRawPins HumaDutSpecMap HumaDutMoveTree.
From Huma Require Import HumaDutCsrPathIqByPins HumaDutCsrPathIqRawChoose.
Module CsrPathIqByBranch.
Import CsrPathIqRawPins CsrPathIqRawChoose.
Definition address st i:=word st (id (MoveTree.addr i)).
Definition earlier st i j:=flag st (id (CsrPathWawPins.producer j)) &&
 (address st i =? word st (id (SpecMap.dest j))).
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Lemma lookup_bit i j:(i<8)%nat -> (j<i)%nat ->
 Z.testbit (contents st (bundle i)) (Z.of_nat (7-j))=earlier st i j.
Proof.
 intros I J. destruct (layout _ I) as (W&U).
 destruct (CsrPathIqRawPins.wires _ I) as (_&_&_&C).
 destruct (C j J) as [D E].
 pose proof (MatchExtract.extract st _ (Z.of_nat (7-j)) 1 _ _ W ltac:(lia) ltac:(lia) ltac:(lia)
   (seek _ _ I J)) as X.
 rewrite <-Reclaim.extract by lia.
 change ((MatchExtract.cut (contents st (bundle i)) (Z.of_nat (7-j)) 1=?1)=earlier st i j).
 rewrite X. unfold MatchExtract.cut. rewrite StqWrite.cut_zero,Z.mod_small by
   (try lia;exact (proj1 (PhysicalPc.get d st H _ _ _ _ (width_of _ _ _ D)))).
 assert (Q:atwidth (CsrPathWawPins.producer j) 1) by (do 7 (destruct j;[vm_compute;auto|]);lia).
 assert (U1:atwidth (MoveTree.addr i) 6) by (do 8 (destruct i;[vm_compute;auto|]);lia).
 destruct (PhysicalPc.get _ _ H _ _ _ _ U1) as [B A].
 destruct (PhysicalPc.get _ _ H _ _ _ _ (proj2 (SpecMap.ports j ltac:(lia)))) as [F G].
 assert (Y:PhysicalGuard.read d st (id (cmp i j)) (word st (id (MoveTree.addr i))=?word st (id (SpecMap.dest j)))).
 { apply (compute _ _ H _ _ _ _ _ _ E).
   unfold same,ev,op,rd,node,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite A,G.
   change (value 1 (Z.land ((Z.b2z (word st (id (MoveTree.addr i)) mod 2^6 =? word st (id (SpecMap.dest j)) mod 2^6) mod 2) mod 2) 1) =
     value 1 (Z.b2z (word st (id (MoveTree.addr i))=?word st (id (SpecMap.dest j))))).
   rewrite (Z.mod_small _ _ B),(Z.mod_small _ _ F). destruct (_=?_);reflexivity. }
 exact (ReadRoute.bit_value _ _ _ _ (TrapLogic.band _ _ H _ _ _ _ _ _ _ D (tap_bit _ _ H _ _ _ Q) Y)).
Qed.
Lemma empty i:(i<8)%nat -> flag st (id (control i))=false ->
 forall j,(j<i)%nat -> earlier st i j=false.
Proof.
 intros I F j J. rewrite <- (lookup_bit _ _ I J).
 destruct (CsrPathIqRawPins.wires _ I) as (_&_&Any&_).
 destruct (layout _ I) as (W&U).
 set (z:=contents st (bundle i)).
 pose proof (MatchTree.evaluate _ _ _ H W) as G. rewrite U in G. fold z in G.
 pose proof G as [B Q]. change (0<=z<256) in B.
 assert (R:PhysicalGuard.read d st (id (control i)) (negb (z =? 0))).
 { apply (compute _ _ H _ _ _ _ _ _ Any).
   unfold any,ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite Q.
   change (value 1 (Z.land ((Z.b2z (negb (z mod 256 =? 0)) mod 2) mod 2) 1) =
      value 1 (Z.b2z (negb (z =? 0)))).
   rewrite (Z.mod_small _ _ B). destruct (z =? 0);reflexivity. }

 change (flag st (id (control i))=false) in F. rewrite (ReadRoute.bit_value _ _ _ _ R) in F.
 apply negb_false_iff in F. apply Z.eqb_eq in F. rewrite F. apply Z.testbit_0_l.
Qed.
End Circuit.
End CsrPathIqByBranch.
