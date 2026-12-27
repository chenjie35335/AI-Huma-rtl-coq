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
From Huma Require Import HumaDutStqFastTypeQOrigin HumaDutStqFastTypeQLink HumaDutNpcNextGates
 HumaDutNpcNextExpect HumaDutNpcNextCarry HumaDutNpcNextTable HumaDutNpcNextPort HumaDutWbRobCommit
 HumaDutSqNextWb HumaDutSqNextFields HumaDutSqNextEntries HumaDutRobDoneProgress.
From Huma Require Import HumaDutStqFastTypeQTag HumaDutStqCommit HumaDutNpc HumaDutLdEnable
 HumaDutSqNextGeneration.

From Huma Require Import HumaDutLdOwnerClass HumaDutRobDoneOffers.

From Huma Require Import HumaDutMemReadyStore HumaDutMemReadyRing.


From Huma Require Import HumaDutStqArray.



From Huma Require Import HumaDutRobDoneDispatch.
From Huma Require Import HumaDutRobDoneSend.

From Huma Require HumaStoreChecker.

From Huma Require Import HumaDutSqNextWbPins HumaDutStqArray HumaDutStqRead HumaDutSqWbd HumaDutReadTree.



From Huma Require Import HumaDutRobDoneRecovery HumaDutRobDoneCapacity.
From Huma Require Import HumaDutNpcNextPacket HumaDutNpcDeepLaunch HumaDutNpcDeepRelay
 HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextDispatch.

From Huma Require Import HumaDutStqFastTypeLink HumaDutRobDoneStep HumaDutRobDoneOrigin
 HumaDutRobDoneSpan HumaDutRobDoneOccupancy HumaDutSqPrefix.
From Huma Require Import HumaDutStqFastTypeQRing HumaDutWbRobIngress.
Module StqFastTypeQREdge.
Import RobOccupancy RobCapacity RobProgress StqFastTypeQRing.
Lemma next start env s t n :
 DutTrace.legal start env s (S t) -> DutTrace.signal (env t) reset_n_id 1 1 -> (n<128)%nat ->
 let st:=fst (s t) in let after:=fst (s (S t)) in
 row after n = if WbRobEdge.replaced st n then SqNextDispatch.packet_kind st (n mod 8) mod 32 else row st n.
Proof.
 intros L R N st after. pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (B:(n mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (I:(n/8<16)%nat) by (apply Nat.div_lt_upper_bound;lia).
 pose proof (SqNextReplay.history _ _ _ _ _ _ L B I) as X.
 unfold row.
 pose proof (WbRobCommit.running _ _ _ _ P R) as G.
 apply (f_equal (@fst Z Z)) in X. cbn [SqNextReplay.replay fst] in X.
 unfold SqNextUpdate.running in X. rewrite G,(StqFastTypeLink.allocation _ _ N) in X.
 fold st after in X. fold (NpcNextDispatch.ty after n) in X.
 cbn [fst]. rewrite <- X. destruct (WbRobEdge.replaced st n).
 - change (SqNextReplay.imported s t (n mod 8) mod 32=SqNextDispatch.packet_kind st (n mod 8) mod 32).
   unfold st. destruct t;[reflexivity|]. now rewrite (SqNextDispatch.earlier _ _ _ _ _ P B).
 - rewrite (SqNextReplay.history _ _ _ _ _ _ P B I). cbn [fst]. rewrite Z.mod_mod by lia. reflexivity.
Qed.
Lemma positive start env s t :
 DutTrace.legal start env s t -> DutTrace.signal (env t) reset_n_id 1 1 -> (0<t)%nat.
Proof.
 intros L R. destruct t as [|t];[|lia]. pose proof (WbRobCommit.running _ _ _ _ L R) as G.
 exact (False_rect _ (Bool.diff_true_false (eq_trans (eq_sym G) (SqNextGeneration.reset0 _ _ _ L)))).
Qed.
Theorem step start env s t :
 DutTrace.legal start env s (S t) -> DutTrace.signal (env t) reset_n_id 1 1 ->
 let st:=fst (s t) in let after:=fst (s (S t)) in
 flag st 89879=false -> edge st after.
Proof.
 intros L R st after F. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H]. fold st in H.
 assert (U:valid st /\ bounded st) by (pose proof (positive _ _ _ _ P R);destruct t;[lia|exact (RobCapacity.on_trace _ _ _ _ P)]).
 destruct U as [V C]. split.
 - assert (M:RobCursor.head after=RobHeadStep.moved st).
   { pose proof (proj1 (RobHeadStep.on_trace _ _ _ _ true L R)) as X.
     change (RobCursor.head after=RobHeadStep.update st) in X. unfold RobHeadStep.update in X. now rewrite F in X. }
   refine (conj M (conj V (conj C _))). intros x X.
   destruct (index st x) as [N Y].
   unfold after. rewrite (next _ _ _ _ _ L R N). fold st. rewrite (RobRetention.replaced _ _ N),(RobAllocation.occupied _ _ H _ _ V C N X (eq_sym Y)).
   reflexivity.
 - intros i A. pose proof (proj1 A) as I.
   destruct (index st (Done.count st+RobEnqueue.rank st i)) as [N Y].
   pose proof (proj2 (RobEnqueue.position _ _ H i A)) as X. unfold RobEnqueue.target in X.
   destruct (StqFastTypeQTag.identified _ _ _ _ H N A (eq_trans X (eq_sym Y))) as [W D].
   unfold after. rewrite (next _ _ _ _ _ L R N). fold st. rewrite W. unfold SqNextDispatch.packet_kind.
   set (m:=idx st (Done.count st+RobEnqueue.rank st i)) in *.
   change (SqNextDispatch.bank (m mod 8)) with (MatchPath.route m).
   unfold StqFastTypeQLink.choice in D. rewrite (WbRobIngress.chosen _ _ m H),D.
   change (StqFastTypeQOrigin.kind st i mod 32=StqFastTypeQOrigin.kind st i).
   apply Z.mod_small. enough (T:proper 5 (MatchDispatch.f21 (WbRobIngress.lane i))) by exact (proj1 (good_tap d st H 5 _ ltac:(lia) T)).
   clear A D. do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia.
Qed.
End StqFastTypeQREdge.
