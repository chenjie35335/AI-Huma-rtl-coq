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
From Huma Require Import HumaDutStateNextInput.
Module StateNextSource.
Import StateNextInput MatchDecodeBus WbRobRetained.
Lemma update start env snapshots j i :
  DutTrace.legal start env snapshots j -> (i<8)%nat ->
  let st:=fst (snapshots j) in
  packet st i =
   if powered (env j) then
     if take_rename st then (StateNextInput.result st i,Z.b2z (elim st i)) else old st i
   else (0,0).
Proof.
  intros L I st. destruct (reset _ _ _ _ L) as [d [H R]].
  destruct (certified i I) as (_&_&_&_&_&_&_&_&T&B).
  unfold packet,st. rewrite (MatchDecodeBus.mask _ _ _ _ _ _ _ _ _ H R T ltac:(lia) (PhysicalPc.get d st H _ _ _ _ B)).
  destruct (powered _);[exact (StateNextInput.project _ _ H _ I)|reflexivity].
Qed.
Lemma hold start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  old (fst (snapshots (S j))) i = packet (fst (snapshots j)) i.
Proof.
  intros L I. destruct (DutEdge.at_edge _ _ _ _ L) as [e [G U]].
  assert (M:In (row i) MatchDispatch.dispatch) by (apply nth_In;exact I).
  pose proof (proj1 (Forall_forall _ _) WbRobDispatch.latch _ M) as A.
  pose proof (proj2 (proj1 (Forall_forall _ _) WbRobOrdinary.latches _ M)) as B.
  unfold old. rewrite (Capture.capture _ _ _ G U _ _ _ A),(Capture.capture _ _ _ G U _ _ _ B). reflexivity.
Qed.
Definition selected (env:nat->State) (snapshots:nat->IFF) i j p :=
  (1<=p<=j)%nat /\ powered (env p)=true /\ take_rename (fst (snapshots p))=true /\
  disabled (fst (snapshots p)) i=false /\
  forall k, (p<k<=j)%nat -> powered (env k)=true /\ take_rename (fst (snapshots k))=false.
Theorem source start env snapshots j i :
  DutTrace.legal start env snapshots j -> (i<8)%nat ->
  WbRobOwned.rename snapshots j i <> 0 ->
  exists p, selected env snapshots i j p /\
  let st:=fst (snapshots p) in
  packet (fst (snapshots j)) i =
    (if elim st i then bypass st i else alloc st i,Z.b2z (elim st i)).
Proof.
  intros L I. intro X. change (fst (packet (fst (snapshots j)) i) <> 0) in X. revert X.
  induction j as [|j IH]; intro NZ.
  - rewrite (update _ _ _ _ _ L I) in NZ.
    destruct L as (x & ins & outs & rows & _ & _ & _ & _ & _ & [_ R] & _).
    change (sfind 2 (env O)=value 1 0) in R.
    unfold powered,flag,word in NZ. rewrite R in NZ. contradiction.
  - rewrite (update _ _ _ _ _ L I) in NZ |- *.
    destruct (powered (env (S j))) eqn:R;[|contradiction].
    destruct (take_rename (fst (snapshots (S j)))) eqn:T.
    + unfold StateNextInput.result in *.
      destruct (disabled _ _) eqn:D;[contradiction|].
      exists (S j). split;[|reflexivity]. repeat split;auto;intros;lia.
    + rewrite (hold _ _ _ _ _ L I) in NZ |- *.
      destruct (IH (DutEdge.previous _ _ _ _ L) NZ) as (p & [B [P [Q [D W]]]] & A).
      exists p. split;[|exact A]. split;[lia|]. refine (conj P (conj Q (conj D _))).
      intros k K. destruct (Nat.eq_dec k (S j)) as [->|E];[auto|apply W;lia].
Qed.
End StateNextSource.
