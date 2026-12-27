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
Module CsrPathExtraInvariant.
Import CsrPathOldMaintain CsrPathFreeBudget CsrPathFreeFire StateNextWindow StateNextPoolHistory WbRobRetained.
Definition guards env s k :=
 (forall q j,(q<j<k)%nat -> ExDivTrace.rst env q=false ->
  (forall r,(q<r<=j)%nat -> ExDivTrace.rst env r=true) ->
  flag (fst(s j)) 89879=true -> total gives s q (S j)<=32 -> funded s q (S j)) /\
 (forall j,(0<j<k)%nat -> ExDivTrace.rst env j=true -> flag (fst(s j)) 89879=false ->
    flag (fst(s j)) 236994=true -> forall r,0<r<33 -> SpecSwitch.restored (fst(s j)) r<>0).
Lemma sufficient init env s k:DutTrace.legal init env s k -> guards env s k -> CsrPathWawInduct.guards env s k.
Proof.
 induction k as [k IH] using lt_wf_ind. intros L [B R]. split;[exact B|].
 intros j J F r U. change (if flag (fst(s j)) 89879 then StateNextRat.rename (fst(s j)) r<>0 else if flag (fst(s j)) 236994 then SpecSwitch.restored (fst(s j)) r<>0 else True). pose proof (prefix _ _ _ _ j L ltac:(lia)) as P.
 destruct (flag (fst(s j)) 89879) eqn:X.
 - apply (CsrPathExtraTag.tags _ _ _ _ P);[|exact U].
   intros q Q _. destruct q as [|q];[lia|].
   pose proof (prefix _ _ _ _ (S q) L ltac:(lia)) as V.
   apply (CsrPathExtraRetire.retiring _ _ _ _ V). apply IH;[lia|exact V|].
   split;[intros u v W;apply B;lia|intros u W;apply R;lia].
 - destruct (flag (fst(s j)) 236994) eqn:Y;[exact (R j J F X Y r U)|exact I].
Qed.
Theorem retiring init env s j:DutTrace.legal init env s (S j) -> guards env s (S j) ->
 CsrPathExtraTag.retiring (fst(s (S j))).
Proof. intros L G. exact (CsrPathExtraRetire.retiring _ _ _ _ L (sufficient _ _ _ _ L G)). Qed.
Definition allowed env s k n:=CsrPathFreeBudget.guards env s k n \/ guards env s k.
Theorem clean init env s k n:DutTrace.legal init env s k -> allowed env s k n -> CsrPathFreeRetire.clean env s k n.
Proof.
 intros L A. apply (CsrPathWawInduct.clean _ _ _ _ _ L).
 destruct A as [A|A];[left;exact A|right;exact (sufficient _ _ _ _ L A)].
Qed.
End CsrPathExtraInvariant.
