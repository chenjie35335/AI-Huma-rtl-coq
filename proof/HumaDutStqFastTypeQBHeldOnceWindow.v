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
From Huma Require Import HumaDutStateNextAge HumaDutStateNextPending HumaDutRobDoneBase
  HumaDutStateNextTag HumaDutStateNextRefine.
From Huma Require Import HumaDutWbRobMask HumaDutWbRobPending HumaDutWbRobSelect HumaDutWbRob HumaDutWbRobPacket HumaDutRobDoneSurvivor
 HumaDutRobDoneHistory HumaDutStateNextLocal HumaDutStateNextProducer HumaDutCsrPathPendingBit HumaDutWbRobRetained HumaDutWbRobEdge
 HumaDutStqFastTypeQBFwdTime HumaDutStqFastTypeQBHeldTime HumaDutStqDataForward HumaDutArbInteger
 HumaDutStqFastTypeQBHeldTime HumaDutStqFastTypeQBHeldWideTime HumaDutStqFastTypeQBHeldOnceOrigin HumaDutStqFastTypeQBHeldOnceIssued HumaDutStqFastTypeQBHeldOnceFunded.
Module StqFastTypeQBHeldOnceWindow.
Import StateNextLocal StateNextProducer WbRobRetained StqFastTypeQBFwdTime StqDataForward.

Import StqFastTypeQBHeldTime StqFastTypeQBHeldWideTime.
Definition source env s k a t :=
 StqFastTypeQBHeldOnceOrigin.pipeline env s k a t \/
 StqFastTypeQBHeldOnceFunded.committed env s k a t \/ once s k a t.
Theorem resolve init env s k a t :
 DutTrace.legal init env s t -> RobHistory.redirects env s t ->
 (1<k<t)%nat -> a<>0 -> ready env s k t -> pressure s k a t ->
 source env s k a t -> once s k a t.
Proof.
 intros L D K N R P [X|[X|X]].
 - exact (StqFastTypeQBHeldOnceIssued.reduce _ _ _ _ _ _ L D (proj2 K) N R P
     (StqFastTypeQBHeldOnceOrigin.reduce _ _ _ _ _ _ L K X)).
 - exact (StqFastTypeQBHeldOnceFunded.reduce _ _ _ k _ _ L ltac:(lia) N R P X).
 - exact X.
Qed.

End StqFastTypeQBHeldOnceWindow.
