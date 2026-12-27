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
From Huma Require Import HumaDutCsrPathIqRawChoose HumaDutCsrPathIqRs1 HumaDutCsrPathWawProducer
 HumaDutSpecZero HumaDutSpecZeroTrace HumaDutCsrPathFreeOffer HumaDutCsrPathFreeReq HumaDutGprPermitFlow
 HumaDutGprPositiveFlow HumaDutMoveLatch HumaDutMoveFlow HumaDutMoveSample HumaDutStateNextInput HumaDutMatchPipeEdge HumaDutGprPositiveFields.
From Huma Require Import HumaDutCsrPathIqByLatest HumaDutCsrPathIqZeroRename HumaDutCsrPathIqByBranch
 HumaDutCsrPathOldMove HumaDutStqFastTypeQBDVersion HumaDutStqFastTypeQBDLookup HumaDutStqFastTypeQBDSample.
Module CsrPathIqByVersion.
Import CsrPathIqRawPins CsrPathIqByBranch StqFastTypeQBDVersion StqFastTypeQBDSample.
Definition floating st i:=flag st (id (w i 1)).
Lemma mux d st i : observed d st -> (i<8)%nat ->
 CsrPathIqRs1.db st i=if floating st i then 0 else
 if flag st (id (control i)) then word st (id (w i 4)) else StateNextInput.bypass st i.
Proof.
 intros H I.
 destruct (CsrPathIqZeroRename.layout _ I) as (D&E&J&K&T). destruct (wires _ I) as (Out&Inr&Any&_).
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ Any)) as W.
 pose proof (LoadLogic.mux d st H _ _ _ 7 _ _ _ _ _ _ Inr ltac:(lia) W
  (PhysicalPc.get _ _ H _ _ _ _ K) (PhysicalPc.get _ _ H _ _ _ _ T)) as M.
 pose proof (LoadLogic.mux _ _ H _ _ _ 7 _ _ _ _ 0 _ Out
   ltac:(lia) (tap_bit _ _ H _ _ _ J) ltac:(split;[lia|reflexivity]) M) as Y.
 change (CsrPathIqRs1.db st i) with (StqWrite.cut (word st (CsrPathIqRs1.raw i)) 0 7).
 rewrite <-D,(MatchFtqBus.same _ _ _ _ _ Y),StqWrite.cut_zero,Z.mod_small by (try lia;exact (proj1 Y)).
 rewrite E. reflexivity.
Qed.
Lemma lookup init env s p i:
 DutTrace.legal init env s (S p) -> (i<8)%nat -> let st:=fst(s(S p)) in
 address st i=MoveFlow.db st i /\
 StateNextInput.bypass st i=StqFastTypeQBDLookup.mapped st (MoveFlow.db st i).
Proof.
 intros L I st.
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [G U]].
 pose proof (Capture.capture _ _ _ G U _ _ _ (MoveSample.addrff _ I)) as Addr.
 pose proof (CsrPathOldMove.decoded _ _ _ _ _ L I) as B.
 unfold st. rewrite (MoveLatch.bits _ _ _ _ _ L I) in B |- *.
 split;[exact Addr|]. rewrite (MoveSample.lookup _ _ _ _ _ L I ltac:(lia)).
 pose proof (Capture.capture _ _ _ G U _ _ _ (MoveSample.mapff (Z.to_nat (MoveSample.key_at (fst(s p)) i)) ltac:(lia))) as M.
 rewrite Z2Nat.id in M by lia. symmetry;exact M.
Qed.
Theorem version init env s a i r p:
 DutTrace.legal init env s a -> RobEnqueue.active (fst(s a)) i ->
 sampling env s a i r p ->
 let st:=fst(s p) in CsrPathIqRs1.db st i=
 if floating st i then 0 else read_at st i (MoveFlow.db st i).
Proof.
 intros L A W st. pose proof (proj1 W) as T. pose proof (proj1 A) as I.
 destruct p;[lia|]. pose proof (WbRobRetained.prefix _ _ _ _ (S p) L ltac:(lia)) as U.
 destruct (Frame.at_edge _ _ _ _ U) as [d H].
 fold st in H. destruct (lookup _ _ _ _ _ U I) as [B E]. fold st in B,E.
 rewrite (mux d st i H I). destruct (floating st i);[reflexivity|].
 assert (R:forall j,(j<i)%nat -> earlier st i j=SpecMap.hit st (MoveFlow.db st i) j).
 { intros j J. rewrite <- B. exact (CsrPathIqByLatest.hit _ _ _ _ _ _ _ _ L A W J). }
 destruct (flag st (id (control i))) eqn:F.
 - destruct (CsrPathIqByLatest.bypass _ _ i H I F) as (j&J&Y&N&C). rewrite C.
   symmetry. apply (later _ _ _ j J).
   + now rewrite <- (R _ J).
   + intros n D. rewrite <- (R n ltac:(lia)). exact (N _ D).
 - rewrite E. symmetry. apply StqFastTypeQBDVersion.prior. intros j J. rewrite <- (R _ J).
   exact (empty _ _ H _ I F _ J).
Qed.
End CsrPathIqByVersion.
