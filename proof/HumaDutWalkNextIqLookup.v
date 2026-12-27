From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutLoadFetch HumaDutEdgeRetire.
From Huma Require Import HumaDutLoadCore HumaDutFetchLine HumaDutRobFlags HumaDutMemoryValid
  HumaDutCsrIrq HumaDutWalkBank2 HumaDutPriority HumaDutPc.
From Huma Require Import HumaDutFetchValid HumaDutWalkBank0 HumaDutWalkBank1.
From Huma Require Import HumaDutReadRoute HumaDutReadTree HumaDutArbBus.
Import LoadLogic.
From Huma Require Import HumaDutWalkNextBare HumaDutWalkNextBareIdle HumaDutStqWrite
  HumaDutPrfEdge HumaDutWalkNextBareMissMux HumaDutWalkNextBareMissStep HumaDutWalkNextBareMissTrace.
Import ArbBus StqWrite WalkMissMux.
From Huma Require Import HumaDutWalkNextBarePhase HumaDutWalkNextBareStop
  HumaDutWalkNextBareActive HumaDutWalkNextBareTrace HumaDutWalkNextBareLive
  HumaDutWalkNextIqSaved HumaDutWalkNextIqOrigin HumaDutWalkNextIqBus HumaDutWalkNextIqStep.
From Huma Require Import HumaDutWalkNextIqRead.
Module WalkIqLookup.
Import WalkPhase WalkIqOrigin.
Lemma latch d st : observed d st -> active (ctrl st) -> flag st 177163=flag st 158920.
Proof.
  intros H A. rewrite (WalkSaved.save _ _ H). destruct (flag st 158920) eqn:Y;[|reflexivity].
  pose proof (proj2 (WalkStop.clear _ _ H A)) as K.
  pose proof (WalkStop.entry _ _ H A Y) as P.
  pose proof (tap_bit _ _ H 261672 866 1109 ltac:(vm_compute;auto)) as X261672.
  pose proof (tap_bit _ _ H 160120 455 305 ltac:(vm_compute;auto)) as X160120.
  pose proof (CsrIrq.land _ _ H 158855 457 162 261672 160120 _ _ ltac:(vm_compute;reflexivity) X261672 X160120) as X158855.
  pose proof (tap_bit _ _ H 160122 453 19 ltac:(vm_compute;auto)) as X160122.
  pose proof (WalkIdle.inv _ _ H 158874 455 306 160122 _ ltac:(vm_compute;reflexivity) X160122) as X158874.
  pose proof (CsrIrq.land _ _ H 158858 461 4 158855 158874 _ _ ltac:(vm_compute;reflexivity) X158855 X158874) as X158858.
  pose proof (tap_bit _ _ H 158859 473 632 ltac:(vm_compute;auto)) as X158859.
  pose proof (CsrIrq.land _ _ H 158860 475 600 158858 158859 _ _ ltac:(vm_compute;reflexivity) X158858 X158859) as X158860.
  pose proof (tap_bit _ _ H 158876 110 156 ltac:(vm_compute;auto)) as X158876.
  pose proof (CsrIrq.land _ _ H 158877 480 4 158860 158876 _ _ ltac:(vm_compute;reflexivity) X158860 X158876) as X158877.

  rewrite (ReadRoute.bit_value _ _ _ _ X158877) in P.
  repeat rewrite andb_true_iff in P. destruct P as [[[[R G] F] _] _]. now rewrite R,G,F,K.
Qed.
Section Trace.
Variables (start:State) (env:nat->State) (snapshots:nat->IFF).
Let s := cycle snapshots.
Lemma write_resp k q t :
  DutTrace.legal start env snapshots k -> producer snapshots k q=Some t -> flag (s t) 159120=true.
Proof.
  induction k as [|k IH];intros L Q;[discriminate|].
  pose proof (DutEdge.previous _ _ _ _ L) as P.
  cbn [producer] in Q. destruct (WalkIqStep.writes (cycle snapshots k) q) eqn:E;[|exact (IH P Q)].
  injection Q as <-. destruct (Frame.at_edge _ _ _ _ P) as [d H].
  unfold WalkIqStep.writes,WalkIqBus.enabled in E. apply andb_true_iff in E as [K _].
  pose proof (CsrIrq.land d (cycle snapshots k) H 160395 483 729 159120 160394 _ _
    ltac:(vm_compute;reflexivity) (tap_bit _ _ H 159120 482 383 ltac:(vm_compute;auto))
    (tap_bit _ _ H 160394 57 322 ltac:(vm_compute;auto))) as R.
  rewrite (ReadRoute.bit_value _ _ _ _ R) in K. exact (proj1 (proj1 (andb_true_iff _ _) K)).
Qed.
Theorem valid k t : DutTrace.legal start env snapshots k ->
  source snapshots k=Some t -> flag (s t) 159120=true.
Proof. exact (write_resp k (WalkIqRead.head (s k)) t). Qed.
Definition recent t z :=
  exists u, (0<u<=t)%nat /\ flag (s u) 158920=true /\ flag (s u) 160114=true /\
    (forall m, (u<m<=t)%nat -> flag (s m) 158920=false) /\
    WalkSaved.link z (word (s u) 329497).
Lemma pending t : DutTrace.legal start env snapshots t -> (0<t)%nat -> active (phase (s t)) ->
  recent t (val (s t) WalkSaved.held).
Proof.
  induction t as [|t IH];[lia|]. intros L N A.
  destruct (WalkLive.active_step _ _ _ _ L A) as (P & R & U).
  pose proof (DutEdge.previous _ _ _ _ L) as L0.
  destruct (Frame.at_edge _ _ _ _ L0) as [d H].
  assert (J:flag (s (S t)) 158920=false).
  { destruct (Frame.at_edge _ _ _ _ L) as [a Y]. rewrite (WalkStop.idle a (s (S t)) Y).
    apply Z.eqb_neq. exact (proj1 A). }
  rewrite (WalkSaved.next (s t) (s (S t)) (PrfEdge.running _ _ _ _ L R)
    (Frame.at_edge _ _ _ _ L)),(latch d (s t) H U).
  destruct (flag (s t) 158920) eqn:I.
  - exists t. split;[lia|]. refine ((conj I (conj (proj1 (proj2 (WalkActive.launch _ _ H U I))) (conj _ _)))).
    + intros m Q. assert (m=S t) by lia. now subst m.
    + exact (WalkSaved.map_bits _ _ H).
  - destruct (IH L0 P (proj1 (WalkStop.wait _ _ H U I))) as (u & B & C & V & M & X).
    exists u. split;[lia|]. refine ((conj C (conj V (conj _ X)))).
    intros m Q. destruct (Nat.eq_dec m (S t)) as [-> | F];[exact J|apply M;lia].
Qed.
Theorem at_reply t : DutTrace.legal start env snapshots t -> (0<t)%nat ->
  flag (s t) 159120=true -> recent t (word (s t) 177166).
Proof.
  intros L N V. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  rewrite (WalkSaved.reply d (s t) H). destruct (flag (s t) 158920) eqn:I.
  - exists t. split;[lia|]. refine ((conj I (conj (proj1 (WalkIdle.control _ _ H (conj V I))) (conj _ _)))).
    + intros;lia.
    + exact (WalkSaved.map_bits _ _ H).
  - exact (pending t L N (WalkActive.reply _ _ H V I)).
Qed.
Theorem from_iq k t : DutTrace.legal start env snapshots k -> (0<t)%nat ->
  source snapshots k=Some t -> recent t (word (s t) 177166).
Proof.
  intros L N Q. destruct (decode _ _ _ _ _ L Q) as [M _].
  exact (at_reply t (WalkOrigin.prefix _ _ _ _ t L ltac:(lia)) N (valid _ _ L Q)).
Qed.
End Trace.
End WalkIqLookup.
