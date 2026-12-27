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
From Huma Require Import HumaDutCsrPathSnapPins HumaDutStateNextExclusive.
From Huma Require Import HumaDutCsrPathSnapSelect HumaDutGprPositiveBit.
From Huma Require Import HumaDutCsrPathSnapMerge HumaDutCsrPathOldMaintain
 HumaDutCsrPathOldLookup HumaDutSpecPins.
From Huma Require Import HumaDutStqFastTypeQBDLatest HumaDutStqFastTypeQBDVersion.
From Huma Require Import HumaDutCsrPathIqVersionBits HumaDutCsrPathSnapBus HumaDutStqFastTypeQBDLookup.
Module CsrPathIqVersionSnap.
Import CsrPathSnapPins CsrPathSnapBus CsrPathIqVersionBits StqFastTypeQBDVersion.
Lemma valid d st i:observed d st -> (i<256)%nat ->
 MatchExtract.cut (contents st (SpecSavePins.bus (slot_no i))) (7*Z.of_nat (rowno i)) 7=
 read_at st (lanes i) (Z.of_nat (rowno i)).
Proof.
 intros H I.
 pose proof (CsrPathSnapSelect.size _ I) as U.
 assert (R:(0<rowno i<33)%nat) by (unfold rowno;pose proof (Nat.mod_upper_bound i 32 ltac:(lia));lia).
 destruct (CsrPathSnapPins.wires _ I) as (D&_&_&_&C&_&_&G).
 destruct (SpecSaveWires.data (slot_no i) ltac:(unfold slot_no;lia)) as (W&Z&_).
 pose proof (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ D)) as O.
 rewrite (MatchExtract.full _ _ _ (7*Z.of_nat (rowno i)) 7 _ H W ltac:(lia) ltac:(lia) ltac:(lia) (pick_tag _ I) (proj1 O)).
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ D ltac:(lia)
   (tap_bit _ _ H _ _ _ (width_of _ _ _ C))
   (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ (G 6%nat ltac:(lia))))
   (PhysicalPc.get _ _ H _ _ _ _ (SpecPins.previous (rowno i) ltac:(lia)))) as M.
 rewrite (MatchFtqBus.same _ _ _ _ _ M).
 destruct (flag st (id (control i))) eqn:T.
 - destruct (CsrPathSnapSelect.select _ _ H _ I T) as (j&J&A&F).
   destruct (CsrPathSnapSelect.vector _ _ H _ I T) as [B V].
   destruct (StqFastTypeQBDLatest.least _ (7-j)%nat B ltac:(lia) (eq_trans (eq_sym V) A)) as [Q K].
   change (word st (id (sum i 7))=read_at st (lanes i) (Z.of_nat (rowno i))).
   rewrite (CsrPathSnapMerge.result _ _ H _ _ I J A). symmetry.
   apply (StqFastTypeQBDVersion.later _ _ _ j J).
   + rewrite <- (lookup_bit _ _ H _ _ I J). exact Q.
   + intros n N. rewrite <- (lookup_bit _ _ H _ n I ltac:(lia)). apply K;lia.
 - rewrite (StqFastTypeQBDVersion.prior _ _ _ (empty _ _ H _ I T)).
   unfold StqFastTypeQBDLookup.mapped. rewrite Nat2Z.id. reflexivity.
Qed.
Theorem tag d st m r:observed d st -> (m<8)%nat -> 0<r<33 ->
 MatchExtract.cut (contents st (SpecSavePins.bus m)) (7*r) 7=read_at st (8-m)%nat r.
Proof.
 intros H M R. set (i:=(Z.to_nat r-1+(7-m)*32)%nat).
 pose proof (valid _ _ i H ltac:(unfold i;lia)) as P.
 assert (E:slot_no i=m).
 { unfold slot_no,lanes,i. rewrite Nat.div_add by lia. rewrite Nat.div_small by lia. lia. }
 assert (N:Z.of_nat (rowno i)=r).
 { unfold rowno,i. rewrite Nat.mod_add by lia. rewrite Nat.mod_small by lia. lia. }
 assert (A:lanes i=(8-m)%nat) by (unfold slot_no in E;pose proof (CsrPathSnapSelect.size i ltac:(unfold i;lia));lia).
 rewrite E,N,A in P. exact P.
Qed.
End CsrPathIqVersionSnap.
