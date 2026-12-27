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
From Huma Require Import HumaDutSpecSaveData HumaDutSpecSavePort HumaDutSpecWire
 HumaDutSpecSwitch HumaDutSpecPins HumaDutSpecBank HumaDutGprPermit.
Module SpecZeroTrace.
Definition clean st:=forall q,(q<32)%nat -> SpecClock.old st q mod 2^7=0.
Lemma restored d st:observed d st -> clean st -> SpecSwitch.restored st 0=0.
Proof.
 intros H C. pose proof (SpecRestore.lookup _ _ H SpecWire.correct) as T.
 pose proof (proj1 (SpecRestore.address _ _ H)) as B.
 change (0<=word st 236989<32) in B.
 change (MatchExtract.cut (bitSlice (word st 219842) 0 (0+231)) 0 7=0).
 rewrite (MatchExtract.nested _ 0 231 0 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 unfold MatchExtract.cut. rewrite Z.add_0_l,StqWrite.cut_zero,T by lia.
 exact (C (Z.to_nat (word st 236989)) ltac:(lia)).
Qed.
Lemma no_grant start env s j:DutTrace.legal start env s (S j) ->
 SpecMap.grant (fst (s (S j))) 0=None.
Proof.
 intro L. destruct (SpecMap.grant _ _) as [m|] eqn:G;[|reflexivity].
 apply find_some in G as [I T]. assert (B:(m<8)%nat) by (cbn [StateNextStep.newest In] in I;intuition lia).
 rewrite (SpecZero.no_hit _ _ _ _ _ L B) in T. discriminate.
Qed.
Definition safe st:=word st 256567=0 /\ clean st.
Lemma selected start env s j:DutTrace.legal start env s j ->
 (j=O \/ safe (fst (s j))) -> MoveSample.map_at (fst (s j)) 0=0.
Proof.
 intros L A. pose proof (SpecSwitch.select _ _ _ _ O L ltac:(lia)) as M.
 cbv zeta in M. change (Z.of_nat O) with 0 in M. rewrite M.
 destruct A as [->|[R C]].
 - rewrite (SpecTimeline.at_zero _ _ _ L). reflexivity.
 - destruct (flag _ PhysicalGuard.running) eqn:K;[|reflexivity].
   destruct (flag _ 89879);[exact (SpecFlush.zero _ _ _ _ L)|].
   destruct (Frame.at_edge _ _ _ _ L) as [d H].
   destruct (flag _ 236994);[exact (restored _ _ H C)|].
   destruct j as [|j];[rewrite (SpecTimeline.at_zero _ _ _ L) in K;discriminate|].
   rewrite (SpecBank.normal _ _ O H ltac:(lia)). change (Z.of_nat O) with 0. rewrite (no_grant _ _ _ _ L). exact R.
Qed.
Theorem maintained start env s j:DutTrace.legal start env s (S j) -> safe (fst (s (S j))).
Proof.
 induction j as [|j IH];intro L;pose proof (DutEdge.previous _ _ _ _ L) as P.
 - split.
   + destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
     exact (eq_trans (Capture.capture _ _ _ H U _ _ _ (MoveSample.mapff O ltac:(lia)))
       (selected _ _ _ _ P (or_introl eq_refl))).
   + intros q Q. rewrite (SpecClock.tick _ _ _ _ _ L Q (SpecCheckpoint.checked _ Q)),
       (GprPermit.reset0 _ _ _ _ P). reflexivity.
 - specialize (IH P). split.
   + destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
     exact (eq_trans (Capture.capture _ _ _ H U _ _ _ (MoveSample.mapff O ltac:(lia)))
       (selected _ _ _ _ P (or_intror IH))).
   + intros q Q. rewrite (SpecClock.tick _ _ _ _ _ L Q (SpecCheckpoint.checked _ Q)).
     destruct (MatchDecodeBus.powered _);[|reflexivity]. unfold SpecClock.next.
     destruct (flag _ _);[|exact (proj2 IH q Q)].
     destruct (Frame.at_edge _ _ _ _ P) as [d H].
     exact (SpecSaveData.payload_zero _ _ H q Q (fun i I=>SpecSavePort.port _ _ _ _ i P I (proj1 IH))).
Qed.
Theorem invariant start env s p :
 DutTrace.legal start env s p -> SpecLast.matches env s 0 p 0.
Proof.
 intros L q a Q W N.
 pose proof (WbRobRetained.prefix _ _ _ _ q L Q) as P.
 unfold SpecTimeline.event in W. cbv zeta in W.
 destruct (flag _ PhysicalGuard.running) eqn:R;[|congruence].
 destruct (flag _ 89879) eqn:F.
 - rewrite (SpecFlush.zero _ _ _ _ P) in W. exact (f_equal (fun z=>match z with Some b=>b|None=>0 end) (eq_sym W)).
 - destruct q as [|q];[rewrite (SpecTimeline.at_zero _ _ _ P) in R;discriminate|].
   destruct (Frame.at_edge _ _ _ _ P) as [d H].
   rewrite (restored _ _ H (proj2 (maintained _ _ _ _ P))),(no_grant _ _ _ _ P) in W.
   destruct (flag _ 236994);[exact (f_equal (fun z=>match z with Some b=>b|None=>0 end) (eq_sym W))|discriminate].
Qed.
End SpecZeroTrace.
