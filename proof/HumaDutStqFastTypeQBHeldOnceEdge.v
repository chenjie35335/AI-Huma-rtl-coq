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
 .
Module StqFastTypeQBHeldOnceEdge.
Import StateNextLocal StateNextProducer WbRobRetained StqFastTypeQBFwdTime StqDataForward.

Definition has st a n := reserved st n /\ recorded_tag st n=a.
Definition fresh st after a :=
 forall n, reserved after n -> WbRobEdge.replaced st n=true -> recorded_tag after n<>a.
Definition quiet (s:nat->IFF) k t a :=
 forall p,(k<=p /\ S p<t)%nat -> fresh (fst(s p)) (fst(s(S p))) a.
Lemma history init env s t k q a n :
 DutTrace.legal init env s t -> RobHistory.redirects env s t ->
 (k<=q<t)%nat -> quiet s k t a -> has (fst(s q)) a n ->
 has (fst(s k)) a n /\ unallocated s k q n.
Proof.
 intros L D [K U] Q. induction K as [|p K IH];intro X.
 - split;[exact X|]. intros m V;lia.
 - destruct X as [V T].
   assert (R:WbRobEdge.replaced (fst(s p)) n=false).
   { destruct (WbRobEdge.replaced _ _) eqn:Y;[|reflexivity].
     exfalso. exact (Q p ltac:(lia) n V Y T). }
   destruct (StateNextLocal.previous _ _ _ _ _ (prefix _ _ _ _ (S p) L ltac:(lia))
      (RobSurvivor.all_steps _ _ _ _ L D p ltac:(lia)) V R) as [A B].
   destruct (IH ltac:(lia) (conj A (eq_trans (eq_sym B) T))) as [F G].
   split;[exact F|]. intros m J. destruct (Nat.eq_dec m p) as [->|N];[exact R|apply G;lia].
Qed.
Lemma owner st a n z : issuer st -> a<>0 -> issued st n a z -> has st a n.
Proof.
 intros I N X. destruct (I _ _ _ X N) as (U&V&T).
 exact (conj (conj (conj (StateNextProducer.bound _ _ _ _ X) (conj U V))
  (fun A=>N (eq_trans (eq_sym T) A))) T).
Qed.
Lemma cleared init env s p a n z :
 DutTrace.legal init env s (S p) -> int_result (fst(s p)) n a z ->
 WbRobEdge.replaced (fst(s p)) n=false -> WbRobEdge.ready (fst(s(S p))) n.
Proof.
 intros L E R. pose proof (StateNextProducer.bound _ _ _ _ (or_introl E)) as N.
 destruct E as (w&l&r&M&A&T&Y&_).
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 apply (WbRobEdge.capture _ _ _ _ _ L N R).
 rewrite (WbRobPending.exact_mask _ _ H _ N).
 assert (B:WbRobPending.any_hit (fst(s p)) n=true).
 { apply existsb_exists. exists w. split.
   - apply in_rev. exact (in_combine_l _ _ _ _ M).
   - unfold WbRobMask.sel,WbRobMask.index.
     rewrite (WbRobSelect.exact_row _ _ _ _ _ (Z.of_nat n) H M ltac:(lia)),<-Y,Z2Nat.id.
     + unfold WbRobPacket.sent in A. rewrite !andb_true_iff in A.
       now rewrite (proj2 (proj1 A)),Z.eqb_refl.
     + exact (proj1 (bitSlice_bounds 101 108 (word (fst(s p)) (id (WbRob.packet w))))). }
 rewrite B,Z.land_spec. destruct (Z.testbit _ _);reflexivity.
Qed.
Lemma cannot_retry init env s k p q n a z :
 DutTrace.legal init env s q -> (k<=q /\ p<q)%nat ->
 unallocated s (Nat.min k p) q n ->
 RobIndex.phy_pending (fst(s k)) n=1 -> int_result (fst(s p)) n a z ->
 ~reserved (fst(s q)) n.
Proof.
 intros L T U W E [[N [_ P]] _].
 pose proof (cleared _ _ _ _ _ _ _ (prefix _ _ _ _ (S p) L ltac:(lia)) E (U p ltac:(lia))) as R.
 apply P. refine (CsrPathPendingBit.finished _ _ _ _ _ _ L N (proj1 T) _ W _).
 - intros m M. apply U;lia.
 - refine (WbRobRetained.preserve _ _ _ (S p) _ _ L ltac:(lia) N _ R q ltac:(lia)).
   intros m M. apply U;lia.
Qed.

End StqFastTypeQBHeldOnceEdge.
