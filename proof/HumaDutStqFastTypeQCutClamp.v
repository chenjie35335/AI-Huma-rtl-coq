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


From Huma Require Import HumaDutStqArray.



From Huma Require Import HumaDutRobDoneDispatch.
From Huma Require Import HumaDutRobDoneSend.

From Huma Require HumaStoreChecker.

From Huma Require Import HumaDutSqNextWbPins HumaDutStqArray HumaDutStqRead HumaDutSqWbd HumaDutReadTree.



From Huma Require Import HumaDutRobDoneRecovery HumaDutRobDoneCapacity.
From Huma Require Import HumaDutNpcNextPacket HumaDutNpcDeepLaunch HumaDutNpcDeepRelay
 HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextDispatch.

From Huma Require Import HumaDutRobDoneStep HumaDutRobDoneOrigin HumaDutRobDoneSpan
 HumaDutRobDoneOccupancy HumaDutSqPrefix.
From Huma Require Import HumaDutWbRobIngress.

From Huma Require Import HumaStore HumaDutSqGates.
From Huma Require Import HumaDutRobDoneSurvival.
From Huma Require Import HumaDutStqFastTypeQStep.

From Huma Require Import HumaDutStqFastTypeQClamp.

From Huma Require Import HumaDutRobDoneGrant.
From Huma Require Import HumaDutIrqWindow.






From Huma Require Import HumaDutStqFastTypeQCutPrefix HumaDutRobDoneRoom.
Module StqFastTypeQCutClamp.
Import StqFastTypeQStep StqFastTypeQClamp.
Lemma formula d st n : observed d st -> good d st 7 (node 117306) n -> flag st 236994=true ->
 kept st=if Z.testbit (word st 117469) 63 && (word st 117541 <? n) then word st 117541 else n.
Proof.
 intros H L F. destruct L as [T0 U].
 destruct (PhysicalPc.get _ _ H 117541 6 784 221 ltac:(vm_compute;auto)) as [X A].
 pose proof (join_value d st 1 6 (RV.lit 1 0) (node 117541) 0 _ ltac:(lia) ltac:(lia) eq_refl A) as B.
 rewrite Done.joined,Z.mul_0_l,Z.add_0_l in B by lia.
 assert (S:PhysicalGuard.read d st 117543 (word st 117541 <? n)).
 { apply (compute _ _ H 117543 1 784 251 (VExprBinOp VBinLt prior (node 117306)) _ ltac:(vm_compute;reflexivity)).
   change (ev d st prior=value 7 (word st 117541)) in B.
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in B,U. rewrite B,U.
   change (value 1 (Z.land ((Z.b2z ((word st 117541 mod 2^7) <? (n mod 2^7)) mod 2) mod 2) 1) =
     value 1 (Z.b2z (word st 117541 <? n))).
   rewrite (Z.mod_small _ _ T0),(Z.mod_small (word st 117541) (2^7) ltac:(lia)).
   destruct (_ <? _);reflexivity. }
 set (a:=Tap 117469 64 (Some 63) 513 123).
 pose proof (RobFlags.bit_at d st H a ltac:(vm_compute;repeat constructor;discriminate)) as J.
 pose proof (LdOwnerClass.both _ _ H (Pin 117544 784 307) (tap_expr 1 a) (node 117543)
    _ _ ltac:(vm_compute;reflexivity) J S) as V.
 assert (M:flag st 117544 = (pick st 1 a=?1) && (word st 117541 <? n)) by exact (ReadRoute.bit_value _ _ _ _ V).
 rewrite <- M in V.
 pose proof (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) as W.
 pose proof (LoadLogic.mux _ _ H 279557 786 24 7 117544 prior (node 117306) _ (word st 117541) _
   ltac:(vm_compute;reflexivity) ltac:(lia) V (conj (A:=0<=word st 117541<2^7) ltac:(lia) B) (conj T0 U)) as D.
 assert (T:drives (Pin 117545 786 49) 7 (VExprCond (node 236994) (node 279557) (node 117306))) by
   (vm_compute;reflexivity).
 pose proof (Stq.result _ _ H _ _ _ _ T (proj2 (LoadLogic.mux _ _ H _ _ _ 7 _ _ _ _ _ _ T ltac:(lia) W D (conj T0 U)))) as E.
 change (kept st=(if flag st 236994 then if flag st 117544 then word st 117541 else n else n)) in E.
 rewrite E,M,F. rewrite <-Reclaim.extract by lia. reflexivity.
Qed.
Lemma cut d st n x : observed d st -> good d st 7 (node 117306) n -> flag st 236994=true ->
 0<=x<=n -> n<=64 ->
 (forall k,0<=k<x -> Z.testbit (word st 117450) k=false) ->
 (x<n -> Z.testbit (word st 117450) x=true) -> kept st=x.
Proof.
 intros H L F X N P Q. rewrite (formula _ _ _ H L F).
 destruct (Z.testbit (word st 117469) 63) eqn:Y.
 - destruct (StqFastTypeQCutPrefix.selected _ _ H Y) as [B [C D]].
   assert (M:x<=word st 117541) by
    (destruct (Z_le_gt_dec x (word st 117541));[assumption|rewrite P in C by lia;discriminate]).
   destruct (word st 117541 <? n) eqn:T;cbn [andb].
   + apply Z.ltb_lt in T. destruct (Z.eq_dec x (word st 117541));[lia|].
     specialize (Q ltac:(lia)). rewrite D in Q by lia. discriminate.
   + apply Z.ltb_ge in T. destruct (Z.eq_dec x n);[lia|].
     specialize (Q ltac:(lia)). rewrite D in Q by lia. discriminate.
 - cbn [andb]. destruct (Z.eq_dec x n);[lia|].
   assert (Z.testbit (word st 117469) 63=true) by
     (apply (StqFastTypeQCutPrefix.any _ _ H);exists x;split;[lia|apply Q;lia]). congruence.
Qed.
End StqFastTypeQCutClamp.
