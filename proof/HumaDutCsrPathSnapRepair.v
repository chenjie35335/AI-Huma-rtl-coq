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
From Huma Require Import HumaDutStateNextMux HumaDutStateNextArray HumaDutStateNextWindow HumaDutStateNextDepth.
From Huma Require Import HumaDutResetOffers HumaDutResetDispatch HumaDutResetRename HumaDutArbBus HumaDutNpcNextCache HumaDutRobDoneOffers HumaDutRobDoneSpan HumaDutRobDoneTally HumaDutCsrIrq.
From Huma Require Import HumaDutCsrPathFreeOffer HumaDutStateNextPriority HumaDutStateNextBalance.
From Huma Require Import HumaDutCsrPathFreeValid HumaDutCsrPathFreeBlock.
From Huma Require Import HumaDutCsrPathFreeBits HumaDutCsrPathFreeOrigin HumaDutGprPermitFlow.
From Huma Require Import HumaDutCsrPathFreeReq HumaDutStateNextExclusive HumaDutCsrPathFreeTag.
From Huma Require Import HumaDutCsrPathFreeFire HumaDutStateNextPushRank.
From Huma Require Import HumaDutCsrPathFreeSum HumaDutExDivTrace HumaDutStateNextPushSpan HumaDutStateNextPushIndex HumaDutStateNextPoolHistory HumaDutStateNextSeed HumaDutCsrPathFreeZero.
From Huma Require Import HumaDutCsrPathFreeHead HumaDutCsrPathFreeRetire HumaDutCsrPathFreeOrigin HumaDutStateNextRetiredTag.
From Huma Require Import HumaDutCsrPathFreeSnapshot HumaDutSpecClock HumaDutSpecCheckpoint
 HumaDutSpecRegister HumaDutCsrPathFreeHole HumaDutCsrPathFreeGuard HumaDutStateNextPushEvent HumaDutStateNextReusedTag HumaDutWbRobNonzero.
From Huma Require Import HumaDutCsrPathFreeClaim HumaDutCsrPathFreeCursor HumaDutCsrPathFreeRecover.
From Huma Require Import HumaDutCsrPathFreeBudget HumaDutCsrPathFreeFire HumaDutCsrPathOldRelease
 HumaDutCsrPathOldLaunch HumaDutCsrPathOldMaintain HumaDutCsrPathOldSwitch HumaDutCsrPathOldLookup
 HumaDutSpecTimeline HumaDutSpecSwitch.
From Huma Require Import HumaDutCsrPathWawProducer HumaDutCsrPathOldInduct.
From Huma Require Import HumaDutCsrPathExtraRetire HumaDutCsrPathExtraTag HumaDutCsrPathWawInduct.
From Huma Require Import HumaDutCsrPathExtraInvariant HumaDutCsrPathSnapSave HumaDutSpecRestore.
From Huma Require Import HumaDutCsrPathSnapInvariant HumaDutCsrPathSnapLaunch HumaDutStqFastTypeQBUnited
 HumaDutNpcDeepTagUnited HumaDutNpcDeepTagLabel HumaDutStqFastTypeQBBirth HumaDutStqFastTypeQPlain
 HumaDutStqFastTypeQREdge HumaDutNpcDeepJointRedirect HumaDutNpcDeepTagQueue HumaDutStqFastTypeQBTagReplay.
Module CsrPathSnapRepair.
Import CsrPathSnapInvariant CsrPathFreeBudget WbRobRetained.
Theorem restore init env s j:DutTrace.legal init env s (S j) ->
 StqFastTypeQPlain.no_atomic s (S j) -> StqFastTypeQBUnited.pending env s (S j) ->
 (0<j)%nat -> ExDivTrace.rst env j=true -> flag (fst(s j)) 236994=true ->
 written env s (SpecCheckpoint.number (fst(s j))) j.
Proof.
 intros L N A J P F. pose proof (DutEdge.previous _ _ _ _ L) as K.
 pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ L N A)) as D.
 destruct (StqFastTypeQBBirth.origin _ _ _ _ L (NpcDeepTagQueue.powered _ _ _ _ K P) D F) as (a&b&B).
 assert (N0:StqFastTypeQPlain.no_atomic s j) by (intros t m T;apply N;lia).
 destruct (NpcDeepTagUnited.shared _ _ _ _ K N0 ltac:(intros t T;apply A;lia)) as (D0&Q&_&R).
 destruct (NpcDeepTagLabel.assigned _ _ _ _ _ _ K D0 N0 Q R F B) as [E Br].
 pose proof (proj1 (A j ltac:(lia) F a b B)) as Ty.
 destruct B as [[Y [G _]] [I _]].
 pose proof (prefix _ _ _ _ a L ltac:(lia)) as U.
 pose proof (StqFastTypeQREdge.positive _ _ _ _ U (proj1 (G a ltac:(lia)))) as Pos.
 destruct a as [|a];[lia|].
 change (written env s (Z.to_nat (StqFastTypeQBBirth.label (fst(s j)))) j). rewrite E.
 destruct (CsrPathSnapLaunch.launched_tag _ _ _ _ _ U I Br Ty) as (t&T&W&V).
 exists t. split;[lia|]. split;[exact W|]. intros u B.
 destruct (Nat.lt_ge_cases u (S a));[apply V;lia|].
 exact (NpcDeepJointRedirect.active _ _ (proj1 (G u ltac:(lia)))).
Qed.
Definition balanced env s k :=
 forall q j,(q<j<k)%nat -> ExDivTrace.rst env q=false ->
  (forall r,(q<r<=j)%nat -> ExDivTrace.rst env r=true) ->
  flag (fst(s j)) 89879=true -> total gives s q (S j)<=32 -> funded s q (S j).
Theorem sufficient init env s k:DutTrace.legal init env s k ->
 StqFastTypeQPlain.no_atomic s k -> StqFastTypeQBUnited.pending env s k -> balanced env s k ->
 CsrPathSnapInvariant.guards env s k.
Proof.
 intros L N A B. split;[exact B|]. intros j J P _ F.
 exact (restore _ _ _ _ (prefix _ _ _ _ (S j) L ltac:(lia))
   ltac:(intros t m T;apply N;lia) ltac:(intros t T;apply A;lia) (proj1 J) P F).
Qed.
Theorem retiring init env s j:DutTrace.legal init env s (S j) ->
 StqFastTypeQPlain.no_atomic s (S j) -> StqFastTypeQBUnited.pending env s (S j) ->
 balanced env s (S j) -> CsrPathExtraTag.retiring (fst(s (S j))).
Proof. intros L N A B. exact (CsrPathSnapInvariant.retiring _ _ _ _ L (sufficient _ _ _ _ L N A B)). Qed.
End CsrPathSnapRepair.
