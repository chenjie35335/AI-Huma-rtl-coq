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
 HumaDutStqFastTypeQBHeldOnceEdge.
Module StqFastTypeQBHeldOnceSlot.
Import StateNextLocal StateNextProducer WbRobRetained StqFastTypeQBFwdTime StqDataForward.

Import StqFastTypeQBHeldOnceEdge.
(* A sampled tag is either already ready, or belongs to one pending
   integer result.  Simultaneous outputs with unrelated ROB numbers
   impose no port restrictions. *)
Definition account st a := forall n z, issued st n a z -> has st a n.
Definition port st n w l r :=
 In (w,(l,r)) WbRob.mapping /\ WbRobPacket.sent st w=true /\ Z.to_nat (WbRob.rob_idx st w)=n.
Definition local st a n :=
 (forall z, ~mem_result st n a z) /\
 (forall w l r w' l' r', port st n w l r -> port st n w' l' r' -> WbRob.regtag st w=a -> WbRob.regtag st w'=a -> r'=r).
Definition seed (s:nat->IFF) k a :=
 forall n, has (fst(s k)) a n ->
 fast (fst(s k)) a=true /\ RobIndex.phy_pending (fst(s k)) n=1 /\
 (forall q m, (Nat.pred k<=q<=k)%nat -> has (fst(s q)) a m -> m=n /\ unallocated s q k n).
Definition source (s:nat->IFF) k a t :=
 seed s k a /\ quiet s k t a /\
 (forall p,(Nat.pred k<=p<t)%nat -> account (fst(s p)) a) /\
 (forall p n,(Nat.pred k<=p<=S k /\ p<t)%nat -> has (fst(s k)) a n -> local (fst(s p)) a n).
Section Run.
Variables init:State.
Variable env:nat->State.
Variable s:nat->IFF.
Variables k t:nat.
Variable a:Z.
Hypotheses (L:DutTrace.legal init env s t) (D:RobHistory.redirects env s t)
 (X:source s k a t).
Lemma before p n z : (Nat.pred k<=p<t)%nat -> issued (fst(s p)) n a z ->
 forall j,(k<=j<=p)%nat -> has (fst(s j)) a n /\ unallocated s j p n.
Proof.
 intros T E j Y. destruct X as [_ [U [I _]]].
 refine (history _ _ _ _ j p a n L D ltac:(lia) _ (I p T _ _ E)).
 intros q Q. apply U;lia.
Qed.
Lemma unique p n z : (k<=p<t)%nat -> issued (fst(s p)) n a z ->
 has (fst(s k)) a n /\ fast (fst(s k)) a=true /\
 forall q m y,(Nat.pred k<=q<t)%nat -> issued (fst(s q)) m a y -> m=n.
Proof.
 intros T E. pose proof (proj1 (before p n z ltac:(lia) E k ltac:(lia))) as A.
 destruct (proj1 X n A) as [F [_ R]]. split;[exact A|]. split;[exact F|].
 intros q m y Q J. destruct (Nat.le_gt_cases k q).
 - exact (proj1 (R k _ ltac:(lia) (proj1 (before q m y Q J k ltac:(lia))))).
 - exact (proj1 (R q _ ltac:(lia) (proj1 (proj2 (proj2 X)) q Q _ _ J))).
Qed.
Lemma exclusive p q : (Nat.pred k<=p<=S k /\ k<=q<t /\ p<q)%nat ->
 busy (fst(s p)) a -> ~busy (fst(s q)) a.
Proof.
 intros B (m&y&E) (n&z&J).
 destruct (unique q n z ltac:(lia) J) as [A [_ T]].
 specialize (T p m y ltac:(lia) E). subst m.
 destruct (proj2 (proj2 (proj2 X)) p n ltac:(lia) A) as [K _].
 pose proof (proj1 (proj2 (proj2 X)) p ltac:(lia) _ _ E) as Own.
 destruct E as [Y|Y];[|exact (K y Y)].
 destruct (before q n z ltac:(lia) J q ltac:(lia)) as [[R _] _].
 refine (cannot_retry _ _ _ k p q n _ _ (prefix _ _ _ _ q L ltac:(lia)) ltac:(lia)
   _ (proj1 (proj2 (proj1 X n A))) Y R).
 intros j M. destruct (Nat.le_gt_cases k j).
 - exact (proj2 (before q n z ltac:(lia) J k ltac:(lia)) j ltac:(lia)).
 - exact (proj2 (proj2 (proj2 (proj1 X n A)) p n ltac:(lia) Own) j ltac:(lia)).
Qed.
Lemma solo p : (k<=p<=S k /\ p<t)%nat ->
 busy (fst(s p)) a -> single (fst(s p)) a.
Proof.
 intros B (n&z&J).
 destruct (unique p n z ltac:(lia) J) as [A [_ T]].
 destruct (proj2 (proj2 (proj2 X)) p n ltac:(lia) A) as [K U].
 split.
 - intros m y E. specialize (T p m y ltac:(lia) (or_intror E)). subst m. exact (K y E).
 - intros w l r w' l' r' M M' P P' Q Q'.
   refine (U w l _ w' l' _ (conj M (conj P _)) (conj M' (conj P' _)) Q Q').
   + exact (T p _ (ArbInteger.result (fst(s p)) r) ltac:(lia)
       (or_introl (ex_intro _ w (ex_intro _ l (ex_intro _ r
        (conj M (conj P (conj Q (conj eq_refl eq_refl))))))))).
   + exact (T p _ (ArbInteger.result (fst(s p)) r') ltac:(lia)
       (or_introl (ex_intro _ w' (ex_intro _ l' (ex_intro _ r'
        (conj M' (conj P' (conj Q' (conj eq_refl eq_refl))))))))).
Qed.
End Run.

End StqFastTypeQBHeldOnceSlot.
