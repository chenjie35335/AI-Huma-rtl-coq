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
 HumaDutStqFastTypeQBHeldOnceEdge HumaDutStqFastTypeQBHeldOnceSlot HumaDutCsrPathIqMoveIdle HumaDutCsrPathPendingFinal HumaDutWbRobExecution HumaDutWbRobNonzero HumaDutWbRobOrdinary HumaDutStateNextReuse HumaDutStateNextSource HumaDutStateNextClaim HumaDutStateNextFree HumaDutStateNextWindow HumaDutStateNextInput.
Module StqFastTypeQBHeldOnceClaim.
Import StateNextLocal StateNextProducer WbRobRetained StqFastTypeQBFwdTime StqDataForward.

Import StqFastTypeQBHeldOnceEdge WbRobNonzero.
Definition tagged env s k n a d i p :=
 allocated_lane s k n d i /\ StateNextSource.selected env s i d p /\
 StateNextInput.elim (fst(s p)) i=false /\
 exists h, StateNextFree.grant (fst(s p)) i a h.
Lemma granted init env s k n a : DutTrace.legal init env s k -> (0<k)%nat ->
 has (fst(s k)) a n -> exists d i p, tagged env s k n a d i p.
Proof.
 intros L K [R <-].
 destruct (CsrPathIqMoveIdle.original _ _ _ _ _ L K R) as (d&i&p&h&V&W&E&B).
 exists d,i,p. exact (conj V (conj W (conj E (ex_intro _ h B)))).
Qed.
Lemma trace init env s k n a d i p : DutTrace.legal init env s k ->
 tagged env s k n a d i p -> StateNextClaim.trace env s k n a d i p.
Proof.
 intros L [[[T [A B]] C] [X [E [h [H [_ [F [G M]]]]]]]].
 pose proof (proj1 X) as I.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ p L ltac:(lia))) as [e J].
 refine (conj T (conj B (conj C (conj X (or_intror (conj E _)))))).
 exists h. exact (conj H (conj F (conj G (eq_trans M (eq_sym (StateNextWindow.selected _ _ J _ H)))))).
Qed.
Lemma same init env s k q n m a d i u b p :
 DutTrace.legal init env s k -> (q<=k)%nat ->
 tagged env s k n a d i p -> tagged env s q m a u b p ->
 ~StateNextReuse.duplicated (fst(s p)) a -> m=n /\ unallocated s q k n.
Proof.
 intros L Q X Y D.
 pose proof (trace _ _ _ _ _ _ _ _ _ L X) as V.
 pose proof (trace _ _ _ _ _ _ _ _ _ (prefix _ _ _ _ q L Q) Y) as W.
 assert (A:~ ((q<S(S d))%nat \/ n<>m)).
 { intro Z. destruct (StateNextReuse.classify _ _ _ _ _ _ _ _ _ _ _ _ _ _ L Q Z V W)
   as [I|[_ [[R _]|[[R _]|R]]]].
   - contradiction.
   - rewrite (proj1 (proj2 (proj2 X))) in R. discriminate.
   - rewrite (proj1 (proj2 (proj2 Y))) in R. discriminate.
   - contradiction. }
 split;[lia|].
 intros j J. apply (proj1 (proj2 V)). lia.
Qed.
Lemma pending_one init env s k n a d i :
 DutTrace.legal init env s k -> has (fst(s k)) a n ->
 allocated_lane s k n d i ->
 WbRobOrdinary.ordinary s d i -> CsrPathPendingFinal.main s d i ->
 RobIndex.phy_pending (fst(s k)) n=1.
Proof.
 intros L [[[N [_ P]] Z] T] A O M.
 pose proof (WbRobExecution.seeded _ _ _ _ _ _ _ L N A Z) as W.
 rewrite (CsrPathPendingFinal.one _ _ _ _ _ _ _ L A O M) in W.
 destruct A as [[K [_ U]] _]. apply Z.bits_inj. intro b.
 destruct (Z.eq_dec b 0) as [->|B].
 - destruct (Z.testbit _ 0) eqn:E;[reflexivity|].
   exfalso. exact (P (CsrPathPendingBit.finished _ _ _ _ _ _ L N K U W E)).
 - rewrite (CsrPathPendingBit.stable _ _ _ _ _ _ b L N K U).
   + destruct b;[contradiction|destruct p;reflexivity|reflexivity].
   + rewrite W. destruct b;[contradiction|destruct p;reflexivity|reflexivity].
Qed.

End StqFastTypeQBHeldOnceClaim.
