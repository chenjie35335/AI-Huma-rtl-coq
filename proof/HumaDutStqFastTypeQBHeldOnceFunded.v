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
 HumaDutStqFastTypeQBHeldOnceEdge HumaDutStqFastTypeQBHeldOnceSlot HumaDutStqFastTypeQBHeldOnceIssued HumaDutStqFastTypeQBHeldWideTime HumaDutCsrPathIqPool HumaDutCsrPathRefGap HumaDutStateNextCounterPort HumaDutExDivTrace HumaDutCsrPathIqRatExact HumaDutStqDataArch.
From Huma Require Import HumaDutStqFastTypeQBHeldOnceSlot.
Module StqFastTypeQBHeldOnceFunded.
Import StateNextLocal StateNextProducer WbRobRetained StqFastTypeQBFwdTime StqDataForward.

Import StqFastTypeQBHeldOnceSlot StqFastTypeQBHeldOnceEdge StqFastTypeQBHeldTime.
Definition positive env s t a :=
 StateNextCounterPort.count (fst(s t)) a<>0 \/
 (CsrPathIqRatExact.history env s t /\
   exists r,0<r<32 /\ StqDataArch.tag_at (fst(s t)) r=a).
Definition committed env s k a t :=
 positive env s t a /\
 (forall p,(k<=p<t)%nat -> CsrPathRefGap.quiet (fst(s p)) a O 8) /\
 (forall p n,(k<=p<t)%nat -> has (fst(s p)) a n -> CsrPathIqPool.separated env s p n) /\
 (forall p,(k<=p<t)%nat -> account (fst(s p)) a).
Lemma absent init env s k a t :
 DutTrace.legal init env s t -> (0<k<t)%nat -> a<>0 -> ready env s k t ->
 committed env s k a t -> forall p,(k<=p<t)%nat -> ~busy (fst(s p)) a.
Proof.
 intros L K N R [A [Q [D I]]] p B (m&z&E).
 pose proof (I p B _ _ E) as O.
 destruct (CsrPathIqPool.empty _ _ _ _ _ (prefix _ _ _ _ p L ltac:(lia))
    ltac:(lia) (proj1 O) (D p m B O)) as [V G]. destruct O as [_ T]. change (WbRobRetained.recorded_tag (fst(s p)) m=a) in T. rewrite T in V,G. clear T.
 assert (C:StateNextCounterPort.count (fst(s t)) a<>0).
 { destruct A as [A|[T [r [H U]]]];[exact A|].
   rewrite <-U. exact (CsrPathIqRatExact.nonzero _ _ _ _ _ L ltac:(lia) H T (fun E=>N (eq_trans (eq_sym U) E))). }
 apply C. destruct p as [|p];[lia|].
 refine (CsrPathRefGap.transfer _ _ _ p _ _ L ltac:(lia) V G _ ltac:(intros;apply Q;lia)).
 intros u Y. destruct (proj1 (R u ltac:(lia))) as [_ F].
 unfold ExDivTrace.rst,flag,word. rewrite F. reflexivity.
Qed.
Lemma reduce init env s k a t :
 DutTrace.legal init env s t -> (0<k<t)%nat -> a<>0 -> ready env s k t ->
 StqFastTypeQBHeldWideTime.pressure s k a t -> committed env s k a t ->
 once s k a t.
Proof.
 intros L K N R P X. pose proof (absent _ _ _ _ _ _ L K N R X) as Z.
 split;[intros p B G;contradiction (Z p B G)|].
 intro F. destruct (StqFastTypeQBHeldOnceIssued.issue _ _ _ _ _ _ L (proj2 K) R P F) as (q&Y&V).
 contradiction (Z q ltac:(lia) V).
Qed.

End StqFastTypeQBHeldOnceFunded.
