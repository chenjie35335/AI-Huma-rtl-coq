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
Module StateNextOwner.
Import StateNextTimeline StateNextCondition StateNextStep WbRobRetained.
Definition owner (snapshots:nat->IFF) k n a t :=
  exists u, WbRobSource.selected snapshots k n t u /\ In u MatchDispatch.dispatch /\
    WbRobOrigin.tag (fst (snapshots t)) u = a /\
    (forall p, (S (S t)<=p<=k)%nat -> recorded_tag (fst (snapshots p)) n = a).

Lemma recorded start env snapshots k n a :
  DutTrace.legal start env snapshots k -> (0<k)%nat -> (n<128)%nat ->
  recorded_tag (fst (snapshots k)) n = a -> a <> 0 -> exists t, owner snapshots k n a t.
Proof.
  intros L K N E A. rewrite <- E in A.
  destruct (WbRobLatest.find _ _ _ _ _ L K N A) as [t [T [W Q]]].
  destruct (WbRobOwner.preserved _ _ _ _ _ _ L N T W Q A) as [_ [u [C [I F]]]].
  pose proof (eq_trans (eq_sym (F k ltac:(lia))) E) as Z.
  exists t,u. split;[exact (conj (conj T (conj W Q)) C)|]. now rewrite Z in F.
Qed.

Definition quiet env snapshots r m k :=
  forall p, (m<p<=k)%nat -> rename_event env snapshots r p = None.
Lemma last_event env snapshots r k :
  DutTrace.signal (env O) reset_n_id 1 0 ->
  exists m, (m<=k)%nat /\ quiet env snapshots r m k /\
      rename_event env snapshots r m = Some (last_tag env snapshots r k).
Proof.
  intros [_ V]. induction k as [|k IH].
  - exists O. split;[lia|]. split;[intros p B;lia|].
    unfold last_tag. cbn [newest latest]. unfold rename_event,word. now rewrite V.
  - unfold last_tag. cbn [newest latest].
    destruct (rename_event env snapshots r (S k)) as [a|] eqn:E.
    + exists (S k). split;[lia|]. split;[intros p B;lia|exact E].
    + destruct IH as [m [B [Q T]]]. exists m. split;[lia|]. split;[|exact T].
      intros p P. destruct (Nat.eq_dec p (S k));[now subst|apply Q;lia].
Qed.

Definition retired (snapshots:nat->IFF) m r a n :=
  let st := fst (snapshots m) in
  exists i, winner st r = Some i /\ (i<8)%nat /\
            Prf.preg st i = a /\ RobPhysical.index st i = n.
Definition provenance env snapshots r k a :=
  exists m, (m<=k)%nat /\ quiet env snapshots r m k /\
    ((DutTrace.signal (env m) reset_n_id 1 0 /\ a = r) \/
     (DutTrace.signal (env m) reset_n_id 1 1 /\
      exists n t, (n<128)%nat /\ retired snapshots m r a n /\ owner snapshots m n a t)).
Lemma history start env snapshots k r :
  DutTrace.legal start env snapshots k -> last_tag env snapshots r k <> 0 ->
  provenance env snapshots r k (last_tag env snapshots r k).
Proof.
  intros L NZ. assert (R : DutTrace.signal (env O) reset_n_id 1 0)
    by (destruct L as (b & i & o & t & _ & _ & _ & _ & _ & Q & _);exact Q).
  destruct (last_event env snapshots r k R) as [m [B [Q E]]]. exists m. split;[exact B|]. split;[exact Q|].
  pose proof (prefix _ _ _ _ _ L B) as P.
  destruct (DutInput.at_edge _ _ _ _ P) as [d [H [A D]]].
  destruct (D _ _ _ Retire.reset_row) as [z [Z V]]. destruct (bool1 z Z) as [b ->].
  assert (U : DutTrace.signal (env m) reset_n_id 1 (Z.b2z b)) by exact (conj Z V).
  change (sfind reset_n_id (env m) = value 1 (Z.b2z b)) in V.
  unfold rename_event,word in E. rewrite V in E.
  destruct b;[right|left;split;[exact U|now injection E]].
  split;[exact U|].
  destruct m as [|m];[discriminate (Retire.unique _ _ _ _ _ R U)|].
  destruct (winner (fst (snapshots (S m))) r) as [i|] eqn:W;[|discriminate].
  injection E as Tag.
  assert (I : (i<8)%nat).
  { unfold winner in W. apply find_some in W as [T _]. cbn [newest In] in T. intuition lia. }
  pose proof (RobCursor.on_trace _ _ _ _ P) as C.
  pose proof (proj1 (RobPort.coordinates _ _ C I)) as N.
  pose proof (slot_tag _ _ _ H C I) as A0.
  destruct (recorded _ _ _ _ _ _ P ltac:(lia) N (eq_trans (eq_sym A0) Tag) NZ) as [t T].
  exists (RobPhysical.index (fst (snapshots (S m))) i),t.
  split;[exact N|]. split;[exists i;auto|exact T].
Qed.
End StateNextOwner.
