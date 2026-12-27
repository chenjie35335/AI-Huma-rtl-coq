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
From Huma Require Import HumaDutMoveGate HumaDutRobDoneDispatch HumaDutRobDoneTally HumaDutSpecPins.
From Huma Require Import HumaDutCsrPathLimitPins.
Module CsrPathLimitSum.
Import CsrPathLimitPins RobTally StateNextInput.
Definition names st v j:=word st (id (MoveTree.slot j))=?v.
Definition aliases st v:=tally (names st v) 33.
Definition older st i:=word st (id (prev i)).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Variable i:nat.
Hypothesis I:(i<8)%nat.
Lemma pulse j:(j<33)%nat -> ev d st (term i j)=value 6 (Z.b2z (names st (bypass st i) j)).
Proof.
 intro J. destruct (wires _ I) as (_&_&_&_&_&F). destruct (F _ J) as [A _].
 destruct (ports_ok _ I) as (_&_&P&_).
 destruct (PhysicalPc.get _ _ H _ _ _ _ (SpecPins.previous _ J)) as [B X].
 destruct (PhysicalPc.get _ _ H _ _ _ _ P) as [D Y].
 apply (StateNextCount.widen d st 5 1 _ _ ltac:(lia) ltac:(lia)).
 split;[destruct (names _ _ _);cbn;lia|]. apply (compute _ _ H _ _ _ _ _ _ A).
 unfold compare,ev,RV.resize,RV.cast,op,node. cbn [evalExpr sfbits]. unfold ev,node in X,Y. cbn [evalExpr] in X,Y. unfold rd in X,Y. rewrite X,Y.
 set (x:=word st (id (MoveTree.slot j))) in *. set (y:=bypass st i).
 fold (bypass st i) in D. fold y in D.
 change (value 1 (Z.land ((Z.b2z (x mod 2^7 =? y mod 2^7) mod 2) mod 2) 1) = value 1 (Z.b2z (x =? y))).
 rewrite (Z.mod_small _ _ B),(Z.mod_small _ _ D). destruct (x =? y);reflexivity.
Qed.
Lemma counted n:(n<=33)%nat -> good d st 6 (partial i n) (tally (names st (bypass st i)) n).
Proof.
 induction n as [|n IH];intro N;[split;[cbn [tally];lia|reflexivity]|].
 destruct (IH ltac:(lia)) as [X A]. pose proof (pulse n N) as P.
 assert (K:0<=tally (names st (bypass st i)) (S n)<2^6) by (pose proof (range (names st (bypass st i)) (S n));lia).
 destruct (wires _ I) as (_&_&_&_&_&F). destruct (F n N) as [_ D].
 split;[exact K|]. apply (compute _ _ H _ _ _ _ _ _ D).
 apply Pack.resize_same;[lia|exact K|]. unfold CsrPathLimitPins.sum,ev. cbn [evalExpr]. unfold ev in A,P. rewrite A,P.
 set (x:=tally (names st (bypass st i)) n) in *. set (y:=Z.b2z (names st (bypass st i) n)).
 assert (Y:0<=y<2^6) by (unfold y;destruct (names _ _ _);cbn;lia).
 change (value 6 (x mod 2^6 + y mod 2^6)=value 6 (x+y)).
 rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y). reflexivity.
Qed.
Lemma tested:PhysicalGuard.read d st (id (le i)) (aliases st (bypass st i)+older st i+1<=?7).
Proof.
 destruct (wires _ I) as (_&M&B&C&D&_).
 pose proof (counted 33 ltac:(lia)) as G.
 pose proof (PhysicalPc.get _ _ H _ _ _ _ D) as P.
 pose proof (StateNextCount.widen d st 2 6 _ _ ltac:(lia) ltac:(lia) G) as X.
 pose proof (StateNextCount.widen d st 4 4 (op (prev i)) _ ltac:(lia) ltac:(lia) P) as Y.
 set (x:=aliases st (bypass st i)) in *. set (y:=older st i).
 assert (A:0<=x<64) by exact (proj1 G). assert (V:0<=y<16) by exact (proj1 P).
 pose proof (RobDispatch.plus d st H _ _ x y _ _ _ C
   (conj (ltac:(lia):0<=x<2^8) X) (conj (ltac:(lia):0<=y<2^8) Y)) as Q.
 rewrite Z.mod_small in Q by lia.
 pose proof (RobDispatch.plus d st H _ _ _ 1 _ _ _ B Q (conj (ltac:(lia):0<=1<2^8) eq_refl)) as T.
 rewrite Z.mod_small in T by lia. destruct T as [U R].
 apply (compute _ _ H _ _ _ _ _ _ M). unfold limit,ev,RV.resize,RV.cast,op,node.
 cbn [evalExpr sfbits]. unfold ev,node in R. cbn [evalExpr] in R. unfold rd in R. rewrite R.
 change (value 1 (Z.land ((Z.b2z ((x+y+1) mod 2^8 <=? 7) mod 2) mod 2) 1)=value 1 (Z.b2z (x+y+1<=?7))).
 rewrite (Z.mod_small _ _ U). destruct (x+y+1<=?7);reflexivity.
Qed.
Theorem bound:elim st i=true -> aliases st (bypass st i)+older st i<=6.
Proof.
 intro E. pose proof (proj1 (wires _ I)) as F. pose proof tested as Y.
 rewrite F in Y. destruct (MoveGate.checked _ I) as (_&_&_&_&_&_&_&_&_&_&_&_&D&_).
 pose proof (proj1 (proj2 (MoveGate.layout _ I))) as M.
 assert (T:atwidth (MoveGate.pin i 1) 1).
 { destruct (MoveGate.checked _ I) as (_&_&_&_&_&_&_&_&_&_&_&_&_&A&_). exact (width_of _ _ _ A). }
 pose proof (tap_bit _ _ H _ _ _ T) as A.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ D A Y) as G.
 pose proof (ReadRoute.bit_value _ _ _ _ G) as Z. rewrite M in Z. unfold elim in E. rewrite E in Z.
 symmetry in Z. apply andb_true_iff in Z as [_ Z]. apply Z.leb_le in Z. lia.
Qed.
End Circuit.
End CsrPathLimitSum.
