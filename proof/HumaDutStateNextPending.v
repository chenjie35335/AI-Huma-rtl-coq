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
From Huma Require Import HumaDutWbRobRest HumaDutWbRobStep HumaDutWbRobKeep HumaDutWbRobPending
 HumaDutWbRobMask HumaDutWbRobCapture.
From Huma Require Import HumaDutPc.
Module StateNextPending.
Import WbRobRetained WbRobMask WbRobRest.
Local Notation net := (row_at cells).
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma suffix l us z :
  later net l us z -> atwidth l 7 -> pending st (Next l) = 0 -> pending st (Next z) = 0.
Proof.
  revert l. induction us as [|u us IH];[intros l ->;auto|].
  intros l [(T & M & D & F & O) Q] R Done.
  pose proof (width_of _ _ _ O) as U. apply (IH _ Q U).
  destruct (WbRobStep.joined d st H _ _ _ (WbRobKeep.mask_value d st H _ _ _ M R D) F) as [y [Y K]].
  pose proof (tap_bit d st H _ _ _ T) as B.
  destruct (LoadLogic.mux d st H _ _ _ 7 _ _ _ _ _ _ O ltac:(lia) B Y
    (PhysicalPc.get _ _ H _ _ _ _ R)) as [_ V].
  change (rd d st (id (out (port u))) = value 7
    (if flag st (id (change_en u)) then y else word st (id l))) in V.
  rewrite (proj1 (typed d st H _ _ _ _ U)) in V.
  cbn [pending]. unfold word at 1. rewrite V.
  destruct (flag st (id (change_en u)));[|exact Done].
  change (bitSlice y 4 7 = 0). rewrite K,Done. reflexivity.
Qed.
Lemma remaining n t : (n<128)%nat -> WbRobRest.verified net n t ->
  RobIndex.phy_pending st n = 0 -> WbRobCapture.remaining st t = 0.
Proof.
  intros N (E & T & L & _) P.
  pose proof (WbRobPending.exact_mask _ _ H n N) as A.
  unfold WbRobPending.residual in A. rewrite E,P in A.
  apply (suffix _ _ _ L T). rewrite A. destruct (WbRobPending.any_hit _ _);reflexivity.
Qed.
End Run.

Lemma step start env snapshots k n :
  DutTrace.legal start env snapshots (S k) -> (n<128)%nat ->
  WbRobEdge.replaced (fst (snapshots k)) n = false ->
  RobIndex.phy_pending (fst (snapshots k)) n = 0 ->
  RobIndex.phy_pending (fst (snapshots (S k))) n = 0.
Proof.
  intros L N R P.
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  pose proof (WbRobEdge.physical n N) as T.
  rewrite (WbRobCapture.outcome _ _ _ _ _ _ L T).
  unfold WbRobEdge.replaced in R. rewrite R,(remaining _ _ H _ _ N T P).
  destruct (flag _ _);reflexivity.
Qed.

(* No writeback path may reassert any of the three cleared groups in
   an allocated slot. Reallocation starts a new lifetime. *)
Lemma stable start env snapshots m k n :
  DutTrace.legal start env snapshots k -> (n<128)%nat -> (m<=k)%nat ->
  unallocated snapshots m k n ->
  RobIndex.phy_pending (fst (snapshots m)) n = 0 ->
  RobIndex.phy_pending (fst (snapshots k)) n = 0.
Proof.
  induction k as [|k IH];intros L N B Q P.
  - assert (m=O) by lia. now subst.
  - destruct (Nat.eq_dec m (S k));[now subst|].
    apply (step _ _ _ _ _ L N (Q k ltac:(lia))).
    refine (IH (DutEdge.previous _ _ _ _ L) N ltac:(lia) _ P).
    intros p J. apply Q. lia.
Qed.
End StateNextPending.
