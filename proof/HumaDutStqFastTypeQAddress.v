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
 HumaDutStqFastTypeOpen HumaDutStqFastTypeScPath HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins
 HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace HumaDutReadRoute.
From Huma Require Import HumaDutSqCursor HumaDutStqUpdate HumaDutSqNextCert HumaDutStqDataForward HumaDutArbMarks HumaDutStqDataPath HumaDutRobDoneTally.
Import Stq StqWrite.
From Huma Require Import HumaDutStqFastTypeQOrigin HumaDutStqFastTypeQLink HumaDutStqFastTypeQRank HumaDutStqFastTypeQGrant HumaDutStqFastTypeQCursor HumaDutStqFastTypeQDecoded.
Module StqFastTypeQAddress.
Import StqFastTypeQRank StqFastTypeQDecoded StqUpdate.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation R := (rd d st).
Local Notation E := (ev d st).
Local Notation start := StqFastTypeQCursor.start.
Local Notation add6 := (SqCursor.add6 d st H).
Lemma origin : R 158359 = value 6 (start st).
Proof.
  pose proof (proj2 (good_tap _ _ H 6 (Tap 247224 6 None 856 714) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate))) as A.
  pose proof (proj2 (good_tap _ _ H 6 (Tap 247222 7 (Some 0) 856 712) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate))) as B.
  pose proof (add6 (Pin 158359 13 121) _ _ _ _ ltac:(vm_compute;reflexivity) A B) as G.
  change (R 158359 = value 6 ((word st 247224 + bitSlice (word st 247222) 0 6) mod 64)) in G.
  rewrite bitSlice_alt in G by lia. unfold bitSlice' in G.
  rewrite Z.pow_0_r,Z.div_1_r,Z.add_mod_idemp_r in G by lia. exact G.
Qed.
Lemma address i : (i<8)%nat ->
 R (id (sum i))=value 7 (start st + rank st i).
Proof.
 intro I. destruct (checked i I) as (_&_&_&_&_&_&D&_).
 assert (T:0<=start st<64) by (apply Z.mod_pos_bound;lia).
 pose proof (RobTally.range (req st) i) as X. fold (rank st i) in X.
 pose proof (join_value d st 1 6 (RV.lit 1 0) (node 158359) 0 (start st)
   ltac:(lia) ltac:(lia) eq_refl origin) as A.
 pose proof (join_value d st 3 4 (RV.lit 3 0) (ref (acc i 7)) 0 (rank st i)
   ltac:(lia) ltac:(lia) eq_refl (proj2 (total d st H i I))) as B.
 rewrite Done.joined,Z.mul_0_l,Z.add_0_l in A,B by lia.
 apply (compute _ _ H _ _ _ _ _ _ D). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
 change (E lhs=value 7 (start st)) in A. change (E (rhs i)=value 7 (rank st i)) in B.
 unfold ev in A,B. rewrite A,B.
 set (x:=start st) in *. set (y:=rank st i) in *.
 change (value 7 (Z.land (((x mod 128+y mod 128) mod 128) mod 128) (Z.ones 7)) = value 7 (x+y)).
 rewrite Z.land_ones, !Z.mod_mod, (Z.mod_small x 128), (Z.mod_small y 128), !Z.mod_small by lia. reflexivity.
Qed.
Lemma location i : (i<8)%nat -> PhysicalGuard.read d st (id (mode i)) true ->
 StqFastTypeQLink.lane st i = (start st + rank st i) mod 64.
Proof.
 intros I T. destruct (checked i I) as (_&_&_&_&_&_&D&M).
 assert (U:member (row_at cells) (sum i) 7).
 { unfold member. unfold drives in D. rewrite D. split;reflexivity. }
 pose proof (fragment d st H _ 7 0 6 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) U) as B.
 unfold grab in B. rewrite (Stq.result d st H _ _ _ _ D (address i I)),cut_zero in B by lia.
 pose proof (LoadLogic.mux d st H _ _ _ 6 _ _ _ _ _ 0 M ltac:(lia) T B
   (conj (A:=0<=0<2^6) ltac:(lia) eq_refl)) as V.
 rewrite (proj2 (links st i I)). exact (Stq.result d st H _ _ _ _ M (proj2 V)).
Qed.
Theorem simultaneous : StqFastTypeQOrigin.requirement st.
Proof.
 intros i A K. destruct (decoded _ _ _ H A K) as [W X].
 rewrite (location i (proj1 A) X).
 exact (StqFastTypeQCursor.assigned d st H _ (StqFastTypeQGrant.enough d st H i A W)).
Qed.
End Net.
End StqFastTypeQAddress.
