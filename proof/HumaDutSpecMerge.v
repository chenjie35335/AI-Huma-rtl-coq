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
From Huma Require Import HumaDutSpecMap HumaDutSpecChoose.
Module SpecMerge.
Import StateNextMap StateNextCondition StateNextStep StateNextPriority SpecMap SpecChoose.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Variable x:path.
Hypothesis V:SpecMap.checked x.
Let w := SpecMap.grant st (arch x).
Lemma chosen i : (i<8)%nat ->
  good d st 7 (op (atn (masked x) i))
       (if use_slot w i then SpecMap.fresh_tag st (7-i) else 0).
Proof.
  intro I. pose proof V as [_ [_ [L [_ [_ [Lo _]]]]]].
  destruct (priority (SpecMap.hit st (arch x))) as [B [Act Bit]].
  destruct (choose _ _ H _ x V (request_value _ _ H _ V) B) as [Low _].
  apply (StateNextMerge.masked_pin d st H _ _ _ _ _ (proj2 (proj2 (use_all _ _ L i I)))).
  - destruct (StateNextInput.ports_ok (7-i) ltac:(lia)) as (_&_&_&_&M&_).
    exact (PhysicalPc.get d st H _ _ _ _ (width_of _ _ _ M)).
  - assert (P : proper 1 (sel x i)).
    { split;[exact (width_of _ _ _ Lo)|]. cbn [sel t offset size]. lia. }
    rewrite (proj2 (good_tap _ _ H 1 _ ltac:(lia) P)).
    unfold pick,sel,t. cbn [key offset]. unfold word.
    rewrite (WbBase.observed_pin d st _ _ _ Low). unfold w,SpecMap.grant. rewrite <- (Bit i I). reflexivity.
Qed.
Definition partial n :=
  match w with None => 0 | Some i => if Nat.leb (7-i) n then SpecMap.fresh_tag st i else 0 end.
Lemma win_bound i : w = Some i -> (i<8)%nat.
Proof. intro E. apply find_some in E as [T _]. cbn [newest In] in T. intuition lia. Qed.
Lemma aggregate n : (n<8)%nat ->
  good d st 7 (op (combined x n)) (partial n).
Proof.
  induction n as [|n IH];intro I.
  - pose proof (chosen 0 ltac:(lia)) as C. unfold partial. destruct w as [i|] eqn:E;[|exact C].
    pose proof (win_bound _ E). cbn [use_slot Nat.sub] in C.
    destruct (Nat.eq_dec i 7) as [->|N];[exact C|].
    rewrite (proj2 (Nat.eqb_neq _ _) N) in C.
    rewrite (proj2 (Nat.leb_gt (7-i) 0) ltac:(lia)). exact C.
  - pose proof V as [_ [_ [_ [_ [_ [_ [_ [Steps _]]]]]]]].
    specialize (IH ltac:(lia)). pose proof (chosen (S n) I) as C.
    assert (T : partial n + (if use_slot w (S n) then SpecMap.fresh_tag st (7-S n) else 0) = partial (S n) /\
       (partial n = 0 \/ (if use_slot w (S n) then SpecMap.fresh_tag st (7-S n) else 0) = 0)).
    { unfold partial,use_slot. destruct w as [i|] eqn:E;[|auto].
      pose proof (win_bound _ E).
      destruct (Nat.eqb i (7-S n)) eqn:K, (Nat.leb (7-i) n) eqn:A, (Nat.leb (7-i) (S n)) eqn:B;
        repeat match goal with
        | U:Nat.leb _ _ = true |- _ => apply Nat.leb_le in U
        | U:Nat.leb _ _ = false |- _ => apply Nat.leb_gt in U
        | U:Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in U
        | U:Nat.eqb _ _ = false |- _ => apply Nat.eqb_neq in U
        end; try lia; subst;auto. }
    rewrite <- (proj1 T). exact (StateNextMerge.merge_pin d st H _ _ _ _ _ (use_all _ _ Steps n ltac:(lia)) IH C (proj2 T)).
Qed.
Lemma next_tag p n : located p n (oldtag x) 7 ->
  word st (id (result x)) =
    match w with Some i => SpecMap.fresh_tag st i | None => word st (oldtag x) end.
Proof.
  intro T.
  pose proof (good_tap d st H 7 (Tap (oldtag x) 7 None p n) ltac:(lia) (conj T eq_refl)) as Old.
  destruct (priority (SpecMap.hit st (arch x))) as [B [Act Bit]].
  destruct (choose _ _ H _ x V (request_value _ _ H _ V) B) as [_ Active].
  rewrite Act in Active.
  pose proof V as [_ [_ [_ [_ [_ [_ [_ [_ Mux]]]]]]]].
  pose proof (LoadLogic.mux d st H _ _ _ _ _ _ _ (exists_hit w) _ _ Mux ltac:(lia) Active
     (aggregate 7 ltac:(lia)) Old) as [Bound Q].
  unfold word at 1. rewrite (WbBase.observed_pin d st _ _ _ Q).
  change ((if exists_hit w then partial 7 else word st (oldtag x)) =
    match w with Some i => SpecMap.fresh_tag st i | None=>word st (oldtag x) end).
  unfold partial. destruct w as [i|];[|reflexivity].
  rewrite (proj2 (Nat.leb_le (7-i) 7) ltac:(lia)). reflexivity.
Qed.
End Run.
End SpecMerge.

