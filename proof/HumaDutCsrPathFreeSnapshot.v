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
From Huma Require Import HumaDutCsrPathFreeChoice HumaDutCsrPathFreePrefix HumaDutCsrPathFreePayload
 HumaDutCsrPathFreeFire HumaDutCsrPathFreeHead HumaDutCsrPathFreeHole HumaDutStateNextWindow
 HumaDutStateNextDepth HumaDutSpecWire HumaDutRobDoneTally.
Module CsrPathFreeSnapshot.
Import CsrPathFreePrefix CsrPathFreeFire CsrPathFreeHead CsrPathFreeHole StateNextWindow.
Lemma width i:(i<8)%nat -> MatchExtract.seek (bus i) 231 7=Some (id (CsrPathFreePrefix.port (7-i)),0).
Proof. do 8 (destruct i;[intro;reflexivity|]);lia. Qed.
Lemma less st m n: RobTally.tally (counted st m) n<=RobTally.tally (used st) n.
Proof.
 induction n as [|n IH];[cbn [RobTally.tally];lia|].
 cbn [RobTally.tally]. unfold counted at 2. destruct (Nat.leb n m),(used st n);cbn [andb Z.b2z];lia.
Qed.
Definition high x:=bitSlice x 231 238.
Lemma bounded d st i:observed d st -> (i<8)%nat -> 0<=head st<=tailptr st -> tailptr st<128 ->
 high (contents st (bus i))<=tailptr st.
Proof.
 intros H I G B. destruct (SpecSaveWires.data _ I) as (W&U&S).
 change (MatchExtract.cut (contents st (bus i)) 231 7<=tailptr st).
 rewrite (MatchExtract.extract st _ 231 7 _ 0 W ltac:(lia) ltac:(lia) ltac:(lia) (width _ I)).
 set (m:=(7-i)%nat). unfold MatchExtract.cut.
 rewrite StqWrite.cut_zero,(CsrPathFreePrefix.advanced _ _ H m ltac:(lia)) by lia.
 pose proof (CsrPathFreeFire.bounded _ _ H) as F. unfold StateNextDepth.depth in F.
 fold (tailptr st) in F. rewrite Z.mod_small in F by lia.
 pose proof (less st m 8). pose proof (RobTally.range (counted st m) 8).
 change (2^7) with 128. rewrite Zmod_mod,Z.mod_small by lia. lia.
Qed.
Lemma saved d st q:observed d st -> (q<32)%nat -> 0<=head st<=tailptr st -> tailptr st<128 ->
 high (word st (id (SpecRegister.payload (SpecRegister.row q))))<=tailptr st.
Proof.
 intros H Q G T. destruct (CsrPathFreePayload.payload _ _ H _ Q) as [X|(i&I&Y&X)].
 - rewrite X. change (0<=tailptr st). lia.
 - rewrite X. exact (bounded _ _ _ H I G T).
Qed.
Definition all_saved st:=forall q,(q<32)%nat -> high (SpecClock.old st q)<=tailptr st.
Lemma restored d st:observed d st -> all_saved st -> branch st<=tailptr st.
Proof.
 intros H S. pose proof (SpecRestore.lookup _ _ H SpecWire.correct) as T.
 pose proof (proj1 (SpecRestore.address _ _ H)) as B.
 change (0<=word st 236989<32) in B. unfold branch. rewrite T.
 exact (S (Z.to_nat (word st 236989)) ltac:(lia)).
Qed.
End CsrPathFreeSnapshot.
