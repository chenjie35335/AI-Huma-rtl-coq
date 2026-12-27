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
From Huma Require Import HumaDutSpecMap HumaDutSpecBank HumaDutSpecSwitch HumaDutMoveSample
 HumaDutStateNextBundlePins HumaDutStateNextTimeline HumaDutStateNextTag HumaDutMatchFtqLogic.
From Huma Require Import HumaDutSpecTimeline HumaDutWbRobRetained HumaDutRobDoneCapacity
 HumaDutRobFlags HumaDutPriority HumaDutStateNextCondition.
From Huma Require Import HumaDutSpecCommit HumaDutSpecAnchor HumaDutSpecLink HumaDutSpecLast HumaDutRobDoneHistory.
From Huma Require Import HumaDutSpecPrior HumaDutSpecSwitch HumaDutStqDataFold.
From Huma Require Import HumaDutSpecCheckpoint.
From Huma Require Import HumaDutSpecZeroTrace.
Module SpecAligned.
Import StateNextTimeline.
Definition checkpoint env (s:nat->IFF) r p j :=
 exists q,SpecAnchor.final_event env s r p q /\
 let st:=fst (s q) in flag st PhysicalGuard.running=true /\
 flag st 89879=false /\ flag st 236994=true /\
 SpecCheckpoint.saved env s q r (last_tag env s r j).
Definition prior env s k r p :=
 match k with O=>False | S j=>SpecPrior.linked env s r p j \/ checkpoint env s r p j end.
Fixpoint visible env (s:nat->IFF) k i r p:Prop :=
 match i with
 | O=>prior env s k r p
 | S h=>if StqDataFold.hit (fst (s k)) h r then SpecLink.writer env s k h r p else visible env s k h r p
 end.
Definition agreement env s k i x p :=
 let r:=bitSlice x 15 20 in
 if r =? 0 then True else visible env s k i r p.
Theorem reduce start env s k i x p :
 DutTrace.legal start env s k -> DutTrace.signal (env k) reset_n_id 1 1 ->
 RobHistory.redirects env s k -> (p<=k)%nat -> agreement env s k i x p -> SpecLink.agreement env s k i x p.
Proof.
 intros L R D P. unfold agreement,SpecLink.agreement.
 pose proof (bitSlice_bounds 15 20 x) as B. set (r:=bitSlice x 15 20) in *.
 destruct (r =? 0) eqn:Z.
 { apply Z.eqb_eq in Z. rewrite Z. intro. exact (SpecZeroTrace.invariant _ _ _ _ (WbRobRetained.prefix _ _ _ _ p L P)). }
 apply Z.eqb_neq in Z.
 change (0<=r<32) in B. induction i as [|h IH].
 - destruct k as [|j];[contradiction|]. intros [A|(q&Q&F&U&V&T)].
   + exact (SpecPrior.sound _ _ _ r _ _ L R D ltac:(lia) A).
   + apply (SpecAnchor.unique _ _ _ _ _ _ Q). unfold SpecTimeline.event.
     rewrite F,U,V. f_equal.
     exact (SpecCheckpoint.restore start env s q r _ (WbRobRetained.prefix _ _ _ _ q L
       (Nat.le_trans _ _ _ (proj1 Q) P)) T).
 - cbn [visible SpecLink.visible]. destruct (StqDataFold.hit _ _ _);[exact (fun A=>A)|exact IH].
Qed.
End SpecAligned.
