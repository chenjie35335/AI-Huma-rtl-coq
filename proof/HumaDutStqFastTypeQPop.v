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
 HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace
 HumaDutReadRoute.
From Huma Require Import HumaDutSqCursor HumaDutStqUpdate HumaDutSqNextCert HumaDutStqDataForward HumaDutArbMarks HumaDutStqDataPath HumaDutRobDoneTally.
Import Stq StqWrite.
From Huma Require Import HumaDutNpcNextGates HumaDutNpcNextExpect HumaDutNpcNextCarry
 HumaDutNpcNextTable HumaDutNpcNextPort HumaDutWbRobCommit HumaDutSqNextWb HumaDutSqNextFields
 HumaDutSqNextEntries HumaDutRobDoneProgress.
From Huma Require Import HumaDutStqCommit HumaDutNpc HumaDutLdEnable HumaDutSqNextGeneration.

From Huma Require Import HumaDutLdOwnerClass HumaDutRobDoneOffers.

From Huma Require Import HumaDutMemReadyStore HumaDutMemReadyRing.

From Huma Require Import HumaDutStqFastTypeQStep.


Module StqFastTypeQPop.
Import StqFastTypeQStep.
Definition ok i:=nth i [(Pin 117552 95 593);(Pin 117559 95 594);(Pin 117566 95 595);(Pin 117572 95 596)] (Pin 0 0 0).
Definition valid i:=nth i [(Pin 117549 57 75);(Pin 117556 57 76);(Pin 117562 57 77);(Pin 117569 57 78)] (Pin 0 0 0).
Definition donep i:=nth i [(Pin 117551 50 3);(Pin 117558 50 4);(Pin 117565 50 5);(Pin 117571 50 6)] (Pin 0 0 0).
Definition low i:=nth i [(Pin 117547 13 430);(Pin 117554 13 431);(Pin 117560 13 432);(Pin 117567 13 433)] (Pin 0 0 0).
Definition room i:=nth i [(Pin 117548 13 114);(Pin 117555 13 115);(Pin 117561 13 116);(Pin 117568 13 117)] (Pin 0 0 0).
Definition flags:=join 4 2 (join 2 1 (node 117572) (node 117566)) (join 2 1 (node 117559) (node 117552)).
Lemma checks i : (i<4)%nat ->
 drives (ok i) 1 (VExprBinOp VBinLAnd (ref (valid i)) (ref (donep i))) /\
 drives (valid i) 1 (VExprBinOp VBinLAnd (ref (low i)) (ref (room i))) /\
 drives (low i) 1 (VExprBinOp VBinGt (node 247221) (RV.lit 7 (Z.of_nat i))) /\
 at_pin (room i) 1 /\ at_pin (donep i) 1.
Proof. intro I. do 4 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma eligible i : (i<4)%nat -> flag_of st (ok i)=true -> Z.of_nat i<SqCursor.committed st.
Proof.
 intro I. destruct (checks _ I) as (A&B&C&D&F).
 assert (R:PhysicalGuard.read d st (id (low i)) (Z.gtb (SqCursor.committed st) (Z.of_nat i))).
 { apply (compute _ _ H _ _ _ _ _ _ C).
   destruct (PhysicalPc.get _ _ H 247221 7 856 711 ltac:(vm_compute;auto)) as [V X].
   unfold ev,RV.resize,RV.cast,node. cbn [evalExpr sfbits]. unfold rd in X. rewrite X.
   fold (SqCursor.committed st) in V.
   change (value 1 (Z.land ((Z.b2z (Z.gtb (SqCursor.committed st mod 2^7) (Z.of_nat i mod 2^7)) mod 2) mod 2) 1) =
       value 1 (Z.b2z (Z.gtb (SqCursor.committed st) (Z.of_nat i)))).
   rewrite (Z.mod_small _ _ V), (Z.mod_small (Z.of_nat i) (2^7) ltac:(lia)). destruct (Z.gtb _ _);reflexivity. }
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ A (Stq.conjunction _ _ H _ _ _ _ _ B R
   (flagbit _ _ H _ D)) (flagbit _ _ H _ F)) as Y.
 unfold flag_of. rewrite (ReadRoute.bit_value _ _ _ _ Y), !andb_true_iff,Z.gtb_lt. tauto.
Qed.
Definition a:=flag st 117552.
Definition b:=flag st 117559.
Definition c:=flag st 117566.
Definition e:=flag st 117572.
Lemma bits : PhysicalGuard.read d st 117552 a /\ PhysicalGuard.read d st 117559 b /\
 PhysicalGuard.read d st 117566 c /\ PhysicalGuard.read d st 117572 e.
Proof.
 repeat split;[exact (tap_bit _ _ H 117552 95 593 ltac:(vm_compute;auto))|
 exact (tap_bit _ _ H 117559 95 594 ltac:(vm_compute;auto))|
 exact (tap_bit _ _ H 117566 95 595 ltac:(vm_compute;auto))|
 exact (tap_bit _ _ H 117572 95 596 ltac:(vm_compute;auto))].
Qed.
Lemma all : PhysicalGuard.read d st 117576 (a&&b&&c&&e).
Proof.
 destruct bits as [A [B [C D]]].
 apply (compute _ _ H 117576 1 105 146 (VExprUniOp VUniAnd flags) _ ltac:(vm_compute;reflexivity)).
 unfold ev,RV.resize,flags,join,RV.cast,node. cbn [evalExpr].
 unfold PhysicalGuard.read in A,B,C,D. rewrite A,B,C,D. destruct a,b,c,e;reflexivity.
Qed.
Lemma extend k w z x : 0<w<2^32 -> good d st w (node k) x -> z=w+1 ->
 good d st z (join z w (RV.lit 1 0) (node k)) x.
Proof.
 intros W [X A] ->. split;[pose proof (Z.pow_le_mono_r 2 w (w+1) ltac:(lia) ltac:(lia));lia|].
 pose proof (join_value d st 1 w (RV.lit 1 0) (node k) 0 x ltac:(lia) W eq_refl A) as B.
 rewrite Done.joined,Z.mul_0_l,Z.add_0_l in B by lia. rewrite Z.add_comm. exact B.
Qed.
Lemma value_pop : pop st=if a&&b&&c&&e then 4 else if a&&b&&c then 3 else if a&&b then 2 else if a then 1 else 0.
Proof.
 destruct bits as [A [B [C D]]].
 pose proof (Stq.conjunction _ _ H (Pin 117574 105 145) 117552 117559 _ _ ltac:(vm_compute;reflexivity) A B) as P.
 pose proof (Stq.conjunction _ _ H (Pin 117575 109 935) 117574 117566 _ _ ltac:(vm_compute;reflexivity) P C) as Q.
 pose proof (LoadLogic.mux _ _ H 279556 105 144 1 117552 (RV.lit 1 1) (RV.lit 1 0) _ 1 0
   ltac:(vm_compute;reflexivity) ltac:(lia) A ltac:(split;[lia|reflexivity]) ltac:(split;[lia|reflexivity])) as U.
 pose proof (LoadLogic.mux _ _ H 279555 109 936 2 117574 (RV.lit 2 2) (join 2 1 (RV.lit 1 0) (node 279556)) _ 2 _
   ltac:(vm_compute;reflexivity) ltac:(lia) P ltac:(split;[lia|reflexivity]) (extend _ 1 2 _ ltac:(lia) U eq_refl)) as V.
 pose proof (LoadLogic.mux _ _ H 279554 115 33 2 117575 (RV.lit 2 3) (node 279555) _ 3 _
   ltac:(vm_compute;reflexivity) ltac:(lia) Q ltac:(split;[lia|reflexivity]) V) as W.
 assert (T:drives (Pin 279553 119 187) 3 (VExprCond (node 117576) (RV.lit 3 4)
    (join 3 2 (RV.lit 1 0) (node 279554)))) by (vm_compute;reflexivity).
 exact (Stq.result _ _ H _ _ _ _ T (proj2 (LoadLogic.mux _ _ H _ _ _ 3 _ _ _ _ 4 _
   T ltac:(lia) all ltac:(split;[lia|reflexivity]) (extend _ 2 3 _ ltac:(lia) W eq_refl)))).
Qed.
Theorem limit : pop st<=SqCursor.committed st.
Proof.
 pose proof (eligible 0%nat ltac:(lia)) as A. change (a=true->0<SqCursor.committed st) in A.
 pose proof (eligible 1%nat ltac:(lia)) as B. change (b=true->1<SqCursor.committed st) in B.
 pose proof (eligible 2%nat ltac:(lia)) as C. change (c=true->2<SqCursor.committed st) in C.
 pose proof (eligible 3%nat ltac:(lia)) as D. change (e=true->3<SqCursor.committed st) in D.
 pose proof (proj1 (PhysicalPc.get _ _ H 247221 7 856 711 ltac:(vm_compute;auto))) as Y.
 fold (SqCursor.committed st) in Y. rewrite value_pop. destruct a,b,c,e;cbn [andb];lia.
Qed.
End Logic.
End StqFastTypeQPop.
