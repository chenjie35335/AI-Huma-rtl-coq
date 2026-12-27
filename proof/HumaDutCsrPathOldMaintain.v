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
From Huma Require Import HumaDutCsrPathFreeFire HumaDutCsrPathFreeReq HumaDutCsrPathOldSwitch
 HumaDutCsrPathOldLookup HumaDutCsrPathOldMove HumaDutSpecSwitch HumaDutSpecBank HumaDutCsrPathFreeZero.
Module CsrPathOldMaintain.
Import CsrPathFreeFire CsrPathFreeReq CsrPathOldLookup.
Definition sound st:=forall r,0<r<33 -> mapped st r<>0.
Definition healthy st:=forall i,(i<8)%nat -> used st i=true -> StateNextInput.alloc st i<>0.
Definition restored st:=forall r,0<r<33 ->
 if flag st 89879 then StateNextRat.rename st r<>0
 else if flag st 236994 then SpecSwitch.restored st r<>0 else True.
Lemma fresh_fire d st m:observed d st -> (m<8)%nat -> flag st (id (SpecMap.enable m))=true ->
 StateNextInput.elim st m=false -> used st m=true.
Proof.
 intros H M E K. destruct (CsrPathFreeFire.wires _ M) as (_&_&D&F).
 destruct (CsrPathFreeReq.network _ M) as (_&_&_&_&V&_).
 destruct (StateNextInput.ports_ok _ M) as [_ [Y _]].
 pose proof (invert _ _ _ _ H V Y K) as Q.
 assert (U:id (SpecMap.enable m)=rat m) by (do 8 (destruct m;[reflexivity|]);lia).
 rewrite U in E. pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ D)) as T.
 change (PhysicalGuard.read d st (rat m) (flag st (rat m))) in T. rewrite E in T.
 exact (ReadRoute.bit_value _ _ _ true (TrapLogic.band _ _ H _ _ _ _ _ true true F T Q)).
Qed.
Lemma from_map init env s j r:DutTrace.legal init env s (S j) -> 0<r<33 ->
 mapped (fst(s (S j))) r=MoveSample.map_at (fst(s j)) r.
Proof.
 intros L R. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 pose proof (Capture.capture _ _ _ H U _ _ _ (MoveSample.mapff (Z.to_nat r) ltac:(lia))) as M.
 rewrite Z2Nat.id in M by lia. exact M.
Qed.
Lemma allocated init env s j i:DutTrace.legal init env s (S j) -> (i<8)%nat ->
 let st:=fst(s (S j)) in sound st -> healthy st ->
 flag st (id (SpecMap.enable i))=true -> SpecTimeline.allocation st i<>0.
Proof.
 intros L I st B A E. destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 unfold SpecTimeline.allocation. destruct (StateNextInput.elim st i) eqn:T.
 - destruct (CsrPathOldMove.alias _ _ _ _ _ L I T) as (r&R&X).
   fold st in X. rewrite X,<- (from_map _ _ _ _ r L ltac:(lia)). apply B;lia.
 - exact (A _ I (fresh_fire _ _ _ H I E T)).
Qed.
Lemma step init env s j:DutTrace.legal init env s (S j) ->
 let st:=fst(s j) in ((j=O)%nat \/ sound st /\ healthy st /\ restored st) ->
 sound (fst(s (S j))).
Proof.
 intros L st Z r R. pose proof (DutEdge.previous _ _ _ _ L) as P.
 rewrite (from_map _ _ _ _ r L R).
 pose proof (CsrPathOldSwitch.select _ _ _ _ (Z.to_nat r) P ltac:(lia)) as X.
 rewrite Z2Nat.id in X by lia. rewrite X. fold st.
 destruct (flag st PhysicalGuard.running) eqn:A.
 - destruct j as [|j];[unfold st in A;rewrite (SpecTimeline.at_zero _ _ _ P) in A;discriminate|].
   destruct Z as [Z|(B&G&C)];[discriminate|]. specialize (C r R).
   destruct (flag st 89879);[exact C|]. destruct (flag st 236994);[exact C|].
   destruct (Frame.at_edge _ _ _ _ P) as [d H]. fold st in H.
   rewrite (SpecBank.normal d st (Z.to_nat r) H ltac:(lia)),Z2Nat.id by lia.
   destruct (SpecMap.grant st r) as [m|] eqn:Q;[|exact (B r R)].
   apply find_some in Q as [M Y].
   assert (I:(m<8)%nat) by (cbn [StateNextStep.newest In] in M;intuition lia).
   rewrite (SpecTimeline.source _ _ _ H I).
   exact (allocated _ _ _ _ _ P I B G (proj1 (proj1 (andb_true_iff _ _) Y))).
 - destruct (Z.eq_dec r 32) as [->|D];[discriminate|]. rewrite SpecTimeline.reset_value by lia. lia.
Qed.
End CsrPathOldMaintain.
