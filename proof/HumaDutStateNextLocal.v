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
Module StateNextLocal.
Import StateNextCondition StateNextStep StateNextTimeline StateNextOwner WbRobRetained.
Definition in_window st n := (Z.of_nat n - RobCursor.head st) mod 128 < Done.count st.
Definition active st n := (n<128)%nat /\ in_window st n /\ RobIndex.phy_pending st n <> 0.
Definition reserved st n := active st n /\ recorded_tag st n <> 0.

(* All four obligations are local to a sampled state or one edge. No
   architectural equality or quantification over histories is needed. *)
Definition issuer st := forall n a z,
  StateNextProducer.issued st n a z -> a<>0 ->
  in_window st n /\ RobIndex.phy_pending st n <> 0 /\ recorded_tag st n = a.
Definition survivor st next := forall n, (n<128)%nat ->
  WbRobEdge.replaced st n = false -> in_window next n -> in_window st n.
Definition allocation st next := forall n, reserved next n ->
  WbRobEdge.replaced st n = true ->
  forall r, 0<r<32 -> StateNextRat.rename st r <> recorded_tag next n.
Definition distinct st := forall n, reserved st n ->
  forall r i, 0<r<32 -> winner st r = Some i ->
    RobPhysical.index st i <> n -> Prf.preg st i <> recorded_tag st n.
Record step st next : Prop := {
  keep : survivor st next;
  allocate : allocation st next;
  unique : distinct st
}.

Lemma previous start env snapshots k n :
  DutTrace.legal start env snapshots (S k) ->
  let st := fst (snapshots k) in let next := fst (snapshots (S k)) in
  survivor st next -> reserved next n -> WbRobEdge.replaced st n = false ->
  reserved st n /\ recorded_tag next n = recorded_tag st n.
Proof.
  intros L st next S0 [[N [W P]] NZ] Old.
  pose proof (WbRobTag.capture _ _ _ _ _ L N Old) as T.
  change (recorded_tag next n = if flag st PhysicalGuard.running then recorded_tag st n else 0) in T.
  destruct (flag st PhysicalGuard.running);[|contradiction].
  split;[|exact T]. split;[|now rewrite <- T].
  split;[exact N|]. split;[exact (S0 _ N Old W)|].
  intro Z. exact (P (StateNextPending.step _ _ _ _ _ L N Old Z)).
Qed.
Lemma new_tag start env snapshots k r :
  DutTrace.legal start env snapshots (S k) -> 0<r<32 ->
  last_tag env snapshots r k = StateNextRat.rename (fst (snapshots k)) r.
Proof.
  intros L B. apply all_registers in B as [y [I <-]].
  rewrite <- (tag _ _ _ _ _ L I). exact (StateNextRat.physical_next _ _ _ _ _ L I).
Qed.
Lemma nonzero_running start env snapshots k n :
  DutTrace.legal start env snapshots (S k) ->
  reserved (fst (snapshots (S k))) n -> DutTrace.signal (env k) reset_n_id 1 1.
Proof.
  intros L [[N _] NZ].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [A D]]].
  destruct (D _ _ _ Retire.reset_row) as [z [Z V]]. destruct (bool1 z Z) as [b ->].
  destruct b;[exact (conj Z V)|]. exfalso.
  exact (NZ (StateNextAge.reset_zero _ _ _ _ _ L (conj Z V) N)).
Qed.

Lemma advance start env snapshots k n r :
  DutTrace.legal start env snapshots (S (S k)) ->
  DutTrace.signal (env (S k)) reset_n_id 1 1 ->
  DutTrace.signal (env (S (S k))) reset_n_id 1 1 ->
  distinct (fst (snapshots (S k))) -> reserved (fst (snapshots (S k))) n -> 0<r<32 ->
  last_tag env snapshots r k <> recorded_tag (fst (snapshots (S k))) n ->
  last_tag env snapshots r (S k) <> recorded_tag (fst (snapshots (S k))) n.
Proof.
  intros L Run U Diff Old B IH.
  unfold last_tag at 1. cbn [newest latest]. unfold rename_event at 1.
  destruct Run as [Bound V]. unfold word at 1. rewrite V.
  change (match option_map (Prf.preg (fst (snapshots (S k))))
         (winner (fst (snapshots (S k))) r) with
     | Some v => v | None => last_tag env snapshots r k end <> recorded_tag (fst (snapshots (S k))) n).
  destruct (winner (fst (snapshots (S k))) r) as [i|] eqn:W;[|exact IH].
  apply (Diff _ Old _ _ B W). intro Same.
  assert (I:(i<8)%nat).
  { unfold winner in W. apply find_some in W as [H _]. cbn [newest In] in H. intuition lia. }
  assert (Ret : retired snapshots (S k) r (Prf.preg (fst (snapshots (S k))) i) n)
    by (exists i;auto).
  exact (proj2 (proj2 (proj1 Old)) (StateNextAge.complete _ _ _ _ _ _ _ L (conj Bound V) U Ret)).
Qed.
Theorem disjoint start env snapshots k n r :
  DutTrace.legal start env snapshots (S k) ->
  DutTrace.signal (env (S k)) reset_n_id 1 1 ->
  (forall p, (p<=k)%nat -> step (fst (snapshots p)) (fst (snapshots (S p)))) ->
  reserved (fst (snapshots (S k))) n -> 0<r<32 ->
  last_tag env snapshots r k <> recorded_tag (fst (snapshots (S k))) n.
Proof.
  induction k as [|k IH]; intros L U St Res B;
    pose proof (nonzero_running _ _ _ _ _ L Res) as Run.
  - destruct L as (b & i & o & t & _ & _ & _ & _ & _ & R & _).
    discriminate (Retire.unique _ _ _ _ _ Run R).
  - destruct (St (S k) (Nat.le_refl _)) as [Sur Fresh Diff].
    destruct (WbRobEdge.replaced (fst (snapshots (S k))) n) eqn:E.
    + rewrite (new_tag _ _ _ _ _ L B). exact (Fresh n Res E r B).
    + destruct (previous _ _ _ _ _ L Sur Res E) as [Old T]. rewrite T.
      specialize (IH (DutEdge.previous _ _ _ _ L) Run (fun p P => St p ltac:(lia)) Old B).
      exact (advance _ _ _ _ _ _ L Run U Diff Old B IH).
Qed.

Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots j ->
  (forall p, (S (S (S p))<=j)%nat -> step (fst (snapshots p)) (fst (snapshots (S p)))) ->
  (forall k, S (S k)=j -> issuer (fst (snapshots k)) /\ distinct (fst (snapshots k))) ->
  DutTrace.guarded (fst (snapshots j)) (nth 112 assert_ports (0,0)).
Proof.
  intros L St Iss. apply (proj2 (StateNextAge.on_trace _ _ _ _ L)).
  intros R t E U V G (r & n & z & B & _ & A & Send & _).
  subst j. destruct (Iss _ eq_refl) as [Issue Diff]. destruct (Issue _ _ _ Send A) as [W [P T]].
  assert (Q : reserved (fst (snapshots (S t))) n).
  { split;[exact (conj (StateNextProducer.bound _ _ _ _ Send) (conj W P))|now rewrite T]. }
  pose proof (DutEdge.previous _ _ _ _ (DutEdge.previous _ _ _ _ L)) as K.
  pose proof (disjoint _ _ _ _ _ _ K V (fun p H => St p ltac:(lia)) Q B) as D.
  exact (advance _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) V U Diff Q B D (eq_sym T)).
Qed.
End StateNextLocal.
