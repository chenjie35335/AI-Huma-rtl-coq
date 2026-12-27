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
From Huma Require Import HumaDutStqFastTypeQPulse HumaDutLdOwnerClass.
Module StqFastTypeQValid.
Import StqFastTypeQPulse.
Definition active i:=nth i [(Pin 53499 436 933);(Pin 53506 463 218);(Pin 53513 486 292)] (Pin 0 0 0).
Definition live i:=nth i [(Pin 53498 433 636);(Pin 53505 458 366);(Pin 53512 484 135)] (Pin 0 0 0).
Definition allow i:=nth i [(Pin 57579 0 310);(Pin 57590 0 314);(Pin 57601 0 318)] (Pin 0 0 0).
Definition bus i := StqUpdate.read_field (age i) 64 63.
Definition ready st i := (pick st 1 (bus i)=?1).
Definition target st i := word st (id (slot i)).
Definition owner st i:=grab st (field i) 38 7.
Definition enabled st i n:= flag_of st (valid i)=true /\ owner st i=Z.of_nat n.
Lemma wired i : (i<3)%nat ->
 at_pin (valid i) 1 /\ at_pin (active i) 1 /\ at_pin (live i) 1 /\ at_pin (allow i) 1 /\
 at_pin (slot i) 6 /\ at_pin (field i) 166 /\ proper 1 (bus i) /\
 drives (valid i) 1 (VExprBinOp VBinBAnd (ref (active i)) (ref (allow i))) /\
 drives (active i) 1 (VExprBinOp VBinLAnd (tap_expr 1 (bus i)) (ref (live i))).
Proof. intro I. do 3 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Lemma select i n : (i<3)%nat -> (n<128)%nat ->
 flag_of st (fst (gate i n))=true -> enabled st i n.
Proof.
 intros I N X. destruct (wired _ I) as (A&_&_&_&_&F&_). destruct (verified _ _ I N) as [P T].
 destruct (fragment d st H _ 166 38 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) F) as [B G].
 assert (K:PhysicalGuard.read d st (id (snd (gate i n))) (owner st i=?Z.of_nat n)).
 { apply (compute _ _ H _ _ _ _ _ _ T).
   unfold test. unfold tag. fold (owner st i) in G,B.
   destruct (Z.of_nat n=?0) eqn:J.
   - apply Z.eqb_eq in J. rewrite J. unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in G. rewrite G.
     set (x:=owner st i) in *.
     change (value 1 (Z.land ((Z.b2z ((x mod 2^7) =? 0) mod 2) mod 2) 1) = value 1 (Z.b2z (x =? 0))).
     rewrite (Z.mod_small _ _ B). destruct (x=?0);reflexivity.
   - unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in G. rewrite G.
     set (x:=owner st i) in *. set (z:=Z.of_nat n).
     change (value 1 (Z.land ((Z.b2z ((x mod 2^7) =? (z mod 2^7)) mod 2) mod 2) 1) = value 1 (Z.b2z (x =? z))).
     rewrite (Z.mod_small _ _ B), (Z.mod_small z (2^7) ltac:(unfold z;lia)). destruct (x =? z);reflexivity. }
 unfold flag_of in X. rewrite (ReadRoute.bit_value _ _ _ _ (Stq.conjunction _ _ H _ _ _ _ _ P (flagbit _ _ H _ A) K)),
   andb_true_iff,Z.eqb_eq in X. exact X.
Qed.
Lemma scheduled i : (i<3)%nat -> flag_of st (valid i)=true ->
 ready st i=true /\ 0<=target st i<64.
Proof.
 intros I V. destruct (wired _ I) as (_&A&B&C&D&_&F&G&L).
 pose proof (LdOwnerClass.both _ _ H _ _ _ _ _ L (RobFlags.bit_at d st H _ F) (flagbit _ _ H _ B)) as E.
 pose proof (flagbit _ _ H _ C) as Z0.
 assert (Y:PhysicalGuard.read d st (id (valid i)) ((ready st i && flag_of st (live i)) && flag_of st (allow i))).
 { apply (compute _ _ H _ _ _ _ _ _ G).
   unfold ev,ref,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in E,Z0. rewrite E,Z0.
   fold (ready st i). destruct (ready st i && flag_of st (live i)),(flag_of st (allow i));reflexivity. }
 unfold flag_of in V. rewrite (ReadRoute.bit_value _ _ _ _ Y) in V.
 exact (conj (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ V)))) (proj1 (StqWrite.full d st H _ 6 ltac:(lia) D))).
Qed.
End Net.
End StqFastTypeQValid.
