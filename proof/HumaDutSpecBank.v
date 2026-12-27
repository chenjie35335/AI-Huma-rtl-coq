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
From Huma Require Import HumaDutSpecMap HumaDutSpecMerge HumaDutSpecPins HumaDutSpecSwitch HumaDutMoveSample
 HumaDutSpecBank0 HumaDutSpecBank1 HumaDutSpecBank2 HumaDutSpecBank3 HumaDutSpecBank4 HumaDutSpecBank5 HumaDutSpecBank6 HumaDutSpecBank7 HumaDutSpecBank8 HumaDutSpecBank9 HumaDutSpecBank10.
Module SpecBank.
Import StateNextMap SpecMap.
Lemma complete i:(i<33)%nat -> exists x,trace i x.
Proof.
 intro I.
 pose proof spec_cert0 as C0.
 do 3 (destruct i;[eexists;exact (Forall_inv C0)|apply Forall_inv_tail in C0]).
 pose proof spec_cert1 as C1.
 do 3 (destruct i;[eexists;exact (Forall_inv C1)|apply Forall_inv_tail in C1]).
 pose proof spec_cert2 as C2.
 do 3 (destruct i;[eexists;exact (Forall_inv C2)|apply Forall_inv_tail in C2]).
 pose proof spec_cert3 as C3.
 do 3 (destruct i;[eexists;exact (Forall_inv C3)|apply Forall_inv_tail in C3]).
 pose proof spec_cert4 as C4.
 do 3 (destruct i;[eexists;exact (Forall_inv C4)|apply Forall_inv_tail in C4]).
 pose proof spec_cert5 as C5.
 do 3 (destruct i;[eexists;exact (Forall_inv C5)|apply Forall_inv_tail in C5]).
 pose proof spec_cert6 as C6.
 do 3 (destruct i;[eexists;exact (Forall_inv C6)|apply Forall_inv_tail in C6]).
 pose proof spec_cert7 as C7.
 do 3 (destruct i;[eexists;exact (Forall_inv C7)|apply Forall_inv_tail in C7]).
 pose proof spec_cert8 as C8.
 do 3 (destruct i;[eexists;exact (Forall_inv C8)|apply Forall_inv_tail in C8]).
 pose proof spec_cert9 as C9.
 do 3 (destruct i;[eexists;exact (Forall_inv C9)|apply Forall_inv_tail in C9]).
 pose proof spec_cert10 as C10.
 do 3 (destruct i;[eexists;exact (Forall_inv C10)|apply Forall_inv_tail in C10]).
 lia.
Qed.
Theorem normal d st i: observed d st -> (i<33)%nat ->
 word st (id (next_pin i))=
 match grant st (Z.of_nat i) with Some m=>fresh_tag st m|None=>word st (id (MoveTree.slot i)) end.
Proof.
 intros H I. destruct (complete _ I) as [x [A [B [C D]]]].
 pose proof (SpecPins.previous i I) as F. unfold atwidth in F. rewrite <-B in F.
 pose proof (SpecMerge.next_tag d st H x D _ _ F) as T.
 rewrite A,B,C in T. exact T.
Qed.
End SpecBank.
