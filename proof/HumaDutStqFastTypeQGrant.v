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
From Huma Require Import HumaDutStqFastTypeQSend HumaDutStqFastTypeQHit HumaDutStqFastTypeQRank HumaDutStqFastTypeQOwners HumaDutStqFastTypeQCursor HumaDutLdOwnerClass HumaDutLdOwnerShift HumaDutRobDoneEnqueue HumaDutRobDoneOffers.
Module StqFastTypeQGrant.
Import StqFastTypeQSend StqFastTypeQHit StqFastTypeQRank StqFastTypeQOwners StqUpdate.
Lemma links i : (i<8)%nat ->
 drives (hot i) 8 (LdOwnerShift.sh (slice (acc i 7) 4 0 3)) /\
 drives (sel i) 8 (VExprCond (ref (grant i)) (ref (hot i)) (RV.lit 8 0)) /\
 send i=sendp i /\ want i=source i.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor|]);lia. Qed.
Section Net.
Variables d st:State.
Hypothesis H: observed d st.
Lemma enabled i j : RobEnqueue.active st i -> req st i=true -> Z.of_nat j=rank st i ->
 StqFastTypeQCursor.enabled st j=true.
Proof.
 intros A W J. pose proof (proj1 A) as I.
 pose proof (RobTally.range (req st) i) as U. fold (rank st i) in U.
 assert (B:(j<8)%nat) by lia.
 destruct (links _ I) as [P [M [K Y]]].
 destruct (StqFastTypeQSend.checked _ I) as (F&_&_&_&_&_&_&C&_&_&_&_&S).
 pose proof (granted _ _ H i A ltac:(rewrite Y;exact W)) as G.
 pose proof (flagbit _ _ H _ C) as V. rewrite G in V.
 pose proof (LoadLogic.mux d st H _ _ _ 8 _ _ _ _ _ 0 M ltac:(lia) V (power _ _ H _ _ I P)
   (conj (A:=0<=0<2^8) ltac:(lia) eq_refl)) as Z0.
 assert (T:member (row_at cells) (sel i) 8).
 { unfold member,at_pin. unfold drives in M. rewrite M. split;reflexivity. }
 destruct (fragment d st H _ 8 (Z.of_nat j) 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) T) as [_ D].
 unfold grab,cut in D. rewrite (Stq.result d st H _ _ _ _ M (proj2 Z0)),J in D.
 change (ev d st (slice (sel i) 8 (rank st i) 1) = value 1 (bitSlice (2^(rank st i)) (rank st i) (rank st i+1))) in D.
 assert (V1:bitSlice (2^(rank st i)) (rank st i) (rank st i+1)=1).
 { rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.div_same by (apply Z.pow_nonzero;lia).
   replace (rank st i+1-rank st i) with 1 by lia. reflexivity. }
 rewrite V1,<- J in D.
 pose proof (flagbit _ _ H _ S) as X. destruct A as [_ R]. apply andb_true_iff in R as [R _].
 rewrite <- F in R. unfold flag_of in X. rewrite R in X. rewrite <- K in X.
 destruct (certified j B) as [L O].
 apply (any d st H (owner j) _ i (fun t Y0=>width _ _ (O t Y0)) L I).
 exact (ReadRoute.bit_value _ _ _ _ (LdOwnerClass.both _ _ H _ _ _ true true (O i I) X D)).
Qed.
Lemma before i k : RobEnqueue.active st i -> (k<i)%nat -> req st k=true -> RobEnqueue.active st k.
Proof.
 intros A K W. pose proof (proj1 A) as I. split;[lia|].
 rewrite (RobEnqueue.prefix d st H i A k K). unfold req in W.
 rewrite <- (proj2 (proj2 (proj2 (links k ltac:(lia))))), (wanted d st H k ltac:(lia)) in W.
 exact (proj1 (andb_prop _ _ W)).
Qed.
Lemma enough i : RobEnqueue.active st i -> req st i=true ->
 0<=rank st i<StqFastTypeQCursor.total st.
Proof.
 intros A W. pose proof (proj1 A) as I. pose proof (RobTally.range (req st) i) as U.
 fold (rank st i) in U. split;[lia|].
 set (n:=S (Z.to_nat (rank st i))).
 assert (B:(n<=8)%nat) by (unfold n;lia).
 assert (T:forall j,(j<n)%nat -> StqFastTypeQCursor.enabled st j=true).
 { intros j J. unfold n in J. destruct (Z.eq_dec (Z.of_nat j) (rank st i)) as [E|E].
   - exact (enabled i _ A W E).
   - destruct (RobEnqueue.onto (req st) i (Z.of_nat j) ltac:(fold (rank st i);lia)) as [k [K [X Y]]].
     exact (enabled k _ (before i k A K X) X (eq_sym Y)). }
 assert (Y:forall m,(m<=8)%nat -> Z.of_nat (Nat.min m n)<=RobTally.tally (StqFastTypeQCursor.enabled st) m).
 { intros m. induction m as [|m IH];intro M;[cbn;lia|].
   specialize (IH ltac:(lia)). cbn [RobTally.tally]. destruct (Nat.lt_ge_cases m n).
   - rewrite T by lia. cbn [Z.b2z];lia.
   - destruct (StqFastTypeQCursor.enabled st m); cbn [Z.b2z];lia. }
 specialize (Y 8%nat ltac:(lia)). unfold StqFastTypeQCursor.total,StqFastTypeQCursor.count,n in *. lia.
Qed.
End Net.
End StqFastTypeQGrant.
