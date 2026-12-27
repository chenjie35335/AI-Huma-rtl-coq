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
From Huma Require Import HumaDutStqFastTypeQCursor HumaDutStqCommit HumaDutNpc HumaDutLdEnable
 HumaDutSqNextGeneration.

From Huma Require Import HumaDutLdOwnerClass HumaDutRobDoneOffers.

From Huma Require Import HumaDutStqFastTypeQFree HumaDutMemReadyStore HumaDutMemReadyRing.

From Huma Require Import HumaDutStqFastTypeQStep HumaDutStqFastTypeQHit.
Module StqFastTypeQClamp.
Import StqFastTypeQCursor StqFastTypeQStep.
Definition extended:=join 7 1 (RV.lit 6 0) (node 225120).
Definition prior:=join 7 6 (RV.lit 1 0) (node 117541).
Definition amount st:=MemReadyRing.count st+total st.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma plus k a b x y : drives k 7 (VExprBinOp VBinAdd a b) ->
 ev d st a=value 7 x -> ev d st b=value 7 y -> 0<=x -> 0<=y -> x+y<128 ->
 good d st 7 (ref k) (x+y).
Proof.
 intros T X Y A B C. split;[lia|]. apply (compute _ _ H _ _ _ _ _ _ T).
 unfold ev,RV.resize,RV.cast in *. cbn [evalExpr]. rewrite X,Y.
 change (value 7 (Z.land (((x mod 128+y mod 128) mod 128) mod 128) (Z.ones 7)) = value 7 (x+y)).
 rewrite Z.land_ones, !Z.mod_mod, (Z.mod_small x 128), (Z.mod_small y 128), !Z.mod_small by lia. reflexivity.
Qed.
Lemma added : good d st 7 (node 115972) (total st).
Proof.
 pose proof (flagbit _ _ H _ (StqFastTypeQHit.request 7%nat ltac:(lia))) as A.
 assert (B : ev d st extended = value 7 (Z.b2z (enabled st 7%nat))).
 { pose proof (join_value d st 6 1 (RV.lit 6 0) (node 225120) 0 (Z.b2z (enabled st 7%nat))
     ltac:(lia) ltac:(lia) eq_refl A) as W. destruct (enabled st 7%nat);exact W. }
 pose proof (RobTally.range (enabled st) 7%nat) as X. fold (count st) in X.
 assert (Y:0<=Z.b2z (enabled st 7%nat)<=1) by (destruct (enabled st 7%nat);cbn;lia).
 exact (plus (Pin 115972 482 246) (count_expr 7) extended _ _ ltac:(vm_compute;reflexivity)
   (count_logic _ _ H 7%nat ltac:(lia)) B ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
Hypothesis C:MemReadyRing.count st<=64.
Lemma allocated : good d st 7 (node 115973) (amount st).
Proof.
 destruct (PhysicalPc.get _ _ H 247222 7 856 712 ltac:(vm_compute;auto)) as [X A].
 fold (MemReadyRing.count st) in X,A.
 destruct added as [Y B]. pose proof (StqFastTypeQFree.limit _ _ H C).
 exact (plus (Pin 115973 483 583) (node 247222) (node 115972) (MemReadyRing.count st) (total st) ltac:(vm_compute;reflexivity) A B
   ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
Hypothesis F:flag st 89879=false.
Lemma unflushed : good d st 7 (node 117306) (amount st).
Proof.
 pose proof (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) as X. rewrite F in X.
 pose proof (good_tap _ _ H 7 (Tap 117305 7 None 486 684) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as A.
 exact (LoadLogic.mux _ _ H 117306 492 47 7 89879 (node 117305) (node 115973) _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) X A allocated).
Qed.
Lemma clamp : kept st <=64 /\ (flag st 236994=false -> kept st=amount st).
Proof.
 destruct (PhysicalPc.get _ _ H 117541 6 784 221 ltac:(vm_compute;auto)) as [X A].
 pose proof (join_value d st 1 6 (RV.lit 1 0) (node 117541) 0 _ ltac:(lia) ltac:(lia) eq_refl A) as B.
 rewrite Done.joined,Z.mul_0_l,Z.add_0_l in B by lia.
 pose proof (tap_bit _ _ H 117544 784 307 ltac:(vm_compute;auto)) as V.
 pose proof (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) as W.
 pose proof (LoadLogic.mux _ _ H 279557 786 24 7 117544 prior (node 117306) _ (word st 117541) _
   ltac:(vm_compute;reflexivity) ltac:(lia) V (conj (A:=0<=word st 117541<2^7) ltac:(lia) B) unflushed) as D.
 assert (T:drives (Pin 117545 786 49) 7 (VExprCond (node 236994) (node 279557) (node 117306))) by
   (vm_compute;reflexivity).
 pose proof (Stq.result _ _ H _ _ _ _ T (proj2 (LoadLogic.mux _ _ H _ _ _ 7 _ _ _ _ _ _ T ltac:(lia) W D unflushed))) as E.
 change (kept st=(if flag st 236994 then if flag st 117544 then word st 117541 else amount st else amount st)) in E.
 pose proof (StqFastTypeQFree.limit _ _ H C). unfold amount in *.
 rewrite E. destruct (flag st 236994),(flag st 117544);split;try lia;congruence.
Qed.
End Logic.
End StqFastTypeQClamp.
