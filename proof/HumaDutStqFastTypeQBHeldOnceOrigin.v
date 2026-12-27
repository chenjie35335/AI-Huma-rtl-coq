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
 HumaDutStqFastTypeQBHeldOnceEdge HumaDutStqFastTypeQBHeldOnceSlot HumaDutStqFastTypeQBHeldOnceClaim HumaDutCsrPathPendingFinal HumaDutWbRobOrdinary HumaDutStateNextReuse.
Module StqFastTypeQBHeldOnceOrigin.
Import StateNextLocal StateNextProducer WbRobRetained StqFastTypeQBFwdTime StqDataForward.

Import StqFastTypeQBHeldOnceEdge StqFastTypeQBHeldOnceSlot StqFastTypeQBHeldOnceClaim.
(* Even when the producer was allocated on the edge immediately before
   the consumer, a second reservation of the same grant is impossible.
   This accounts for stalls in the rename stage via StateNextUnique. *)
Definition startup env s k a :=
 forall n d i p, has (fst(s k)) a n -> tagged env s k n a d i p ->
 fast (fst(s k)) a=true /\
 (WbRobOrdinary.ordinary s d i /\ CsrPathPendingFinal.main s d i) /\
 (forall q m u b r,(Nat.pred k<=q<=k)%nat -> has (fst(s q)) a m ->
    tagged env s q m a u b r -> (m<>n \/ (q<S(S d))%nat) ->
    p=r /\ ~StateNextReuse.duplicated (fst(s p)) a).
Lemma grants init env s k a :
 DutTrace.legal init env s k -> (1<k)%nat -> startup env s k a -> seed s k a.
Proof.
 intros L B X n A.
 destruct (granted _ _ _ _ _ _ L ltac:(lia) A) as (d&i&p&P).
 destruct (X n d i p A P) as [F [[O M] R]].
 split;[exact F|]. split;[exact (pending_one _ _ _ _ _ _ _ _ L A (proj1 P) O M)|].
 intros q m Q G.
 destruct (Nat.eq_dec m n) as [T|N].
 - subst m. destruct (Nat.le_gt_cases (S(S d)) q) as [Y|Y].
   + split;[reflexivity|]. intros x B0. apply (proj2 (proj2 (proj1 (proj1 P))));lia.
   + destruct (granted _ _ _ _ _ _ (prefix _ _ _ _ q L ltac:(lia)) ltac:(lia) G) as (u&b&r&S).
     destruct (R _ _ _ _ _ Q G S (or_intror Y)) as [<- D].
     exact (same _ _ _ _ _ _ _ _ _ _ _ _ _ L (proj2 Q) P S D).
 - destruct (granted _ _ _ _ _ _ (prefix _ _ _ _ q L ltac:(lia)) ltac:(lia) G) as (u&b&r&S).
   destruct (R _ _ _ _ _ Q G S (or_introl N)) as [<- D].
   exact (same _ _ _ _ _ _ _ _ _ _ _ _ _ L (proj2 Q) P S D).
Qed.
Definition pipeline env s k a t:=
 (seed s k a \/ startup env s k a) /\ quiet s k t a /\
 (forall p,(Nat.pred k<=p<t)%nat -> account (fst(s p)) a) /\
 (forall p n,(Nat.pred k<=p<=S k /\ p<t)%nat -> has (fst(s k)) a n -> local (fst(s p)) a n).
Lemma reduce init env s k a t :
 DutTrace.legal init env s t -> (1<k<t)%nat ->
 pipeline env s k a t -> StqFastTypeQBHeldOnceSlot.source s k a t.
Proof.
 intros L B [X Y]. split;[|exact Y]. destruct X as [X|X];[exact X|].
 exact (grants _ _ _ _ _ (prefix _ _ _ _ k L ltac:(lia)) (proj1 B) X).
Qed.

End StqFastTypeQBHeldOnceOrigin.
