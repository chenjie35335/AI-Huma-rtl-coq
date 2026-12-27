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
From Huma Require Import HumaDutStateNextFresh.
Module StateNextInput.
Import StateNextFresh MatchTree MatchExtract.
Definition alloc st i := word st (id (free (port i))).
Definition bypass st i := word st (id (alias_key (port i))).
Definition elim st i := flag st (id (move (port i))).
Definition disabled st i := flag st (id (fp (port i))).
Definition result st i :=
  if disabled st i then 0 else if elim st i then bypass st i else alloc st i.
Definition fields x := (cut x 161 7,cut x 132 1).
Definition packet st i := fields (word st (MatchDecodeBus.in_key i)).
Definition old st i :=
  (pick st 7 (MatchDispatch.f4 (MatchDecodeBus.row i)),pick st 1 (MatchDispatch.f6 (MatchDecodeBus.row i))).
Lemma ports_ok i : (i<8)%nat -> StateNextFresh.valid (port i).
Proof.
  intro I. apply (proj1 (Forall_forall _ _) StateNextFresh.checked).
  unfold port. apply nth_In. exact I.
Qed.
Lemma locs i : (i<8)%nat ->
  let r:=MatchDecodeBus.row i in
  offset (MatchDispatch.f4 r) = None /\ proper 7 (MatchDispatch.f4 r) /\
  offset (MatchDispatch.f6 r) = None /\ proper 1 (MatchDispatch.f6 r).
Proof.
  intro I. cbv zeta. do 8 (destruct i; [vm_compute;repeat constructor;discriminate|]);lia.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma choice i : (i<8)%nat -> word st (id (dst (port i))) = result st i.
Proof.
  intro I. destruct (ports_ok _ I) as (F & M & A & B & X & Y).
  pose proof (LoadLogic.mux _ _ H _ _ _ 7 _ _ _ _ _ _ X ltac:(lia)
    (tap_bit _ _ H _ _ _ M) (PhysicalPc.get _ _ H _ _ _ _ A) (PhysicalPc.get _ _ H _ _ _ _ B)) as T.
  exact (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ 7 _ _ _ _ 0 _ Y ltac:(lia)
    (tap_bit _ _ H _ _ _ F) ltac:(split;[lia|reflexivity]) T)).
Qed.
Lemma project i : (i<8)%nat ->
  fields (word st (id (MatchPipe.dest (MatchRename.port i)))) =
  if MatchDecodeBus.take_rename st then (result st i,Z.b2z (elim st i)) else old st i.
Proof.
  intro I. destruct (proj1 (Forall_forall _ _) MatchRename.certified_all _
    (@nth_In MatchPipe.stage i MatchRename.stages MatchRename.s0 I)) as [[A [B [C _]]] [T U]].
  fold (MatchRename.port i) in A,B,C,T,U.
  pose proof (evaluate _ _ _ H T) as X. rewrite B in X.
  pose proof (evaluate _ _ _ H U) as Y. rewrite C in Y.
  pose proof (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ A ltac:(lia)
    (tap_bit d st H 223849 453 15 ltac:(vm_compute;auto)) X Y)) as V.
  destruct (wired i I) as (A1 & A2 & A3 & A4).
  rewrite V. unfold MatchDecodeBus.take_rename,fields.
  destruct (flag st 223849).
  - destruct (ports_ok i I) as (_ & M & _ & _ & _ & D).
    rewrite (full d st _ 161 7 _ H T ltac:(lia) ltac:(lia) ltac:(lia) A1
      (proj1 (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ D)))).
    rewrite (full d st _ 132 1 _ H T ltac:(lia) ltac:(lia) ltac:(lia) A2
      (proj1 (PhysicalPc.get _ _ H _ _ _ _ M))), (choice _ I).
    f_equal. pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ M)) as Mob. unfold elim,flag. destruct (bool1 _ Mob) as [b R]. rewrite R. destruct b;reflexivity.
  - destruct (locs _ I) as (O & Q & J & L).
    destruct (good_tap _ _ H 7 _ ltac:(lia) Q) as [P _].
    destruct (good_tap _ _ H 1 _ ltac:(lia) L) as [R _].
    unfold old,pick in *. rewrite O in P |- *. rewrite J in R |- *.
    rewrite (full d st _ 161 7 _ H U ltac:(lia) ltac:(lia) ltac:(lia) A3 P).
    rewrite (full d st _ 132 1 _ H U ltac:(lia) ltac:(lia) ltac:(lia) A4 R). reflexivity.
Qed.
End Circuit.
End StateNextInput.
