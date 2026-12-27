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
From Huma Require Import HumaDutStateNextExclusive HumaDutResultCheck HumaDutResult.
From Huma Require Import HumaDutCsrPathFreeChoice HumaDutCsrPathSnapSelect.
From Huma Require Import HumaDutCsrPathSnapPins HumaDutStateNextCount HumaDutStateNextCounter
 HumaDutStateNextBalance HumaDutStateNextCounterPort HumaDutStateNextReusedTag HumaDutStateNextPushIndex.
From Huma Require Import HumaDutCsrPathRefPins HumaDutRobDoneTally HumaDutRobDoneDispatch HumaDutRobDoneCursor HumaDutExDivTrace.
Module CsrPathRefSum.
Import CsrPathRefPins StateNextReusedTag.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Variable v:nat.
Hypothesis V:(v<128)%nat.
Lemma pulse u j:(j<8)%nat ->
 ev d st (term v u j)=value 4 (Z.b2z (StateNextCount.ref st u (Z.of_nat v) j)).
Proof.
 intro J. destruct (wires _ V) as (_&_&_&_&_&F). destruct (F u j J) as [A [B _]].
 assert (T:proper 7 (StateNextCount.arg u j)) by (destruct u;[exact (proj1 (Prf.checked j J))|apply StateNextCount.old_ok;assumption]).
 destruct (good_tap d st H 7 _ ltac:(lia) T) as [X E].
 set (x:=pick st 7 (StateNextCount.arg u j)) in *.
 assert (R:PhysicalGuard.read d st (id (cmp v u j)) (x=?Z.of_nat v)).
 { apply (compute _ _ H _ _ _ _ _ _ A).
   unfold compare. destruct (Nat.eqb_spec v 0) as [D|D].
   - rewrite D. unfold not5,ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in E. rewrite E.
     change (value 1 (Z.land ((Z.b2z ((x mod 2^7) =? 0) mod 2) mod 2) 1) = value 1 (Z.b2z (x =? 0))).
     rewrite (Z.mod_small _ _ X). destruct (x =? 0);reflexivity.
   - unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in E. rewrite E.
     change (value 1 (Z.land ((Z.b2z (x mod 2^7 =? Z.of_nat v mod 2^7) mod 2) mod 2) 1)
          = value 1 (Z.b2z (x =? Z.of_nat v))).
     rewrite (Z.mod_small _ _ X), (Z.mod_small (Z.of_nat v) (2^7) ltac:(lia)). destruct (x =? Z.of_nat v);reflexivity. }
 apply (StateNextCount.widen d st 3 1 _ _ ltac:(lia) ltac:(lia)).
 split;[destruct (StateNextCount.ref _ _ _ _);cbn;lia|].
 exact (TrapLogic.band _ _ H _ _ _ _ _ _ _ B (StateNextCount.live_ok _ _ H _ J) R).
Qed.
Lemma counted u n:(n<=8)%nat ->
 good d st 4 (partial v u n) (changes st u (Z.of_nat v) n).
Proof.
 induction n as [|n IH];intro N;[split;[unfold changes;cbn [RobTally.tally];lia|reflexivity]|].
 destruct (IH ltac:(lia)) as [X A]. pose proof (pulse u n N) as P.
 assert (K:0<=changes st u (Z.of_nat v) (S n)<2^4).
 { pose proof (RobTally.range (StateNextCount.ref st u (Z.of_nat v)) (S n)). unfold changes. lia. }
 destruct (wires _ V) as (_&_&_&_&_&F). destruct (F u n N) as (_&_&D).
 split;[exact K|]. apply (compute _ _ H _ _ _ _ _ _ D).
 apply Pack.resize_same;[lia|exact K|]. unfold sum,ev. cbn [evalExpr]. unfold ev in A,P. rewrite A,P.
 set (x:=changes st u (Z.of_nat v) n) in *. set (y:=Z.b2z (StateNextCount.ref st u (Z.of_nat v) n)).
 assert (Y:0<=y<2^4) by (unfold y;destruct (StateNextCount.ref _ _ _ _);cbn;lia).
 change (value 4 (x mod 2^4 + y mod 2^4)=value 4 (x+y)).
 rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y). reflexivity.
Qed.
End Run.
End CsrPathRefSum.
