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
From Huma Require Import HumaDutPtwNextRetire HumaDutPtwNextPage HumaDutPtwNextDelivered HumaDutWalkNextIqLookup.
From Huma Require Import HumaDutPtwNextLookup.
Module PtwLookupValid.
Import WalkPhase.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma current (I:WalkIdle.hit st) : flag st 160120=true /\ flag st 159122=flag st 160122.
Proof.
  pose proof (WalkIdle.idle _ _ H I) as idle.
  pose proof (tap_bit _ _ H 261672 866 1109 ltac:(vm_compute;auto)) as R.
  pose proof (WalkIdle.inv _ _ H 158869 14 134 261672 _ ltac:(vm_compute;reflexivity) R) as X.
  pose proof (CsrIrq.land _ _ H 158853 357 415 158869 160230 _ _ ltac:(vm_compute;reflexivity) X
    (tap_bit _ _ H 160230 356 419 ltac:(vm_compute;auto))) as A.
  pose proof (CsrIrq.land _ _ H 160120 455 305 160114 160119 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 160114 360 168 ltac:(vm_compute;auto))
    (tap_bit _ _ H 160119 453 18 ltac:(vm_compute;auto))) as P.
  pose proof (CsrIrq.land _ _ H 158854 457 161 158853 160120 _ _ ltac:(vm_compute;reflexivity) A P) as U.
  pose proof (CsrIrq.land _ _ H 158855 457 162 261672 160120 _ _ ltac:(vm_compute;reflexivity) R P) as V.
  pose proof (CsrIrq.lor _ _ H 158856 461 3 158854 158855 _ _ ltac:(vm_compute;reflexivity) U V) as W.
  pose proof (CsrIrq.land _ _ H 158857 475 601 158856 158870 _ _ ltac:(vm_compute;reflexivity) W
    (tap_bit _ _ H 158870 473 633 ltac:(vm_compute;auto))) as L.
  pose proof (ReadTree.select_bit _ _ H 159119 480 8 158920 (node 158857) (node 158887)
    true _ _ ltac:(vm_compute;reflexivity) idle (ReadTree.good_bit _ _ _ _ L)
    (ReadTree.good_bit _ _ _ _ (tap_bit _ _ H 158887 162 394 ltac:(vm_compute;auto)))) as Q.
  pose proof (CsrIrq.land _ _ H 159120 482 383 177162 159119 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 177162 96 134 ltac:(vm_compute;auto)) Q) as Y.
  pose proof (ReadRoute.bit_value _ _ _ _ Y) as E. rewrite (proj1 I) in E.
  symmetry in E. apply andb_true_iff in E as [_ E].
  pose proof (CsrIrq.land _ _ H 158866 480 5 158857 160122 _ _ ltac:(vm_compute;reflexivity) L
    (tap_bit _ _ H 160122 453 19 ltac:(vm_compute;auto))) as T.
  pose proof (ReadRoute.bit_value d st _ _ (CsrIrq.land _ _ H 159122 482 381 158920 158866 _ _
      ltac:(vm_compute;reflexivity) idle T)) as F.
  split;[|rewrite E in F;exact F].
  rewrite (ReadRoute.bit_value _ _ _ _ P).
  destruct (flag st 160114 && flag st 160119);[reflexivity|].
  rewrite !andb_false_r in E. discriminate.
Qed.
Lemma pending : active (ctrl st) -> flag st 158920=true ->
  flag st 160120=true /\ flag st 160122=false.
Proof.
  intros U I.
  pose proof (WalkStop.entry _ _ H U I) as P.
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
  repeat rewrite andb_true_iff in P. destruct P as [[[[R G] F] _] _]. now rewrite G,(proj1 (negb_true_iff _) F).
Qed.
Lemma ppn : flag st 160120=true -> flag st 160122=false ->
  word st 160125=bitSlice (word st 329866) 12 32.
Proof.
  intros V F. pose proof (tap_bit _ _ H 160120 455 305 ltac:(vm_compute;auto)) as X.
  pose proof (tap_bit _ _ H 160122 453 19 ltac:(vm_compute;auto)) as Y. rewrite V in X. rewrite F in Y.
  pose proof (WalkIdle.inv _ _ H 160123 455 308 160122 _ ltac:(vm_compute;reflexivity) Y) as N.
  pose proof (CsrIrq.land _ _ H 160124 457 165 160120 160123 _ _ ltac:(vm_compute;reflexivity) X N) as G.
  assert (Z0:good d st 20 (RV.lit 20 0) 0) by (split;[lia|reflexivity]).
  pose proof (good_tap d st H 20 (Tap 329866 32 (Some 12) 451 215) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate)) as A.
  exact (WalkBare.measured _ _ H 160125 20 461 8 _ ltac:(vm_compute;auto)
    (mux d st H 160125 461 8 20 160124 (tap_expr 20 (Tap 329866 32 (Some 12) 451 215))
       (RV.lit 20 0) true _ _ ltac:(vm_compute;reflexivity) ltac:(lia) G A Z0)).
Qed.
End Run.
Section Trace.
Variables (start:State) (env:nat->State) (snaps:nat->IFF).
Let s:=fun t=>fst (snaps t).
Lemma launched t u : DutTrace.legal start env snaps t -> active (phase (s t)) ->
  PtwRetire.latest snaps t u -> active (ctrl (s u)).
Proof.
  induction t as [|t IH];intros L A (N & I & Rest);[lia|].
  destruct (WalkLive.active_step _ _ _ _ L A) as (P & R & U).
  pose proof (DutEdge.previous _ _ _ _ L) as L0.
  destruct (Frame.at_edge _ _ _ _ L0) as [d H].
  assert (Q:(u<=t)%nat).
  { destruct (Nat.eq_dec u (S t)) as [->|];[|lia].
    destruct (Frame.at_edge _ _ _ _ L) as [a Y]. rewrite (WalkStop.idle _ _ Y) in I.
    apply Z.eqb_eq in I. exfalso. exact (proj1 A I). }
  destruct (Nat.eq_dec u t) as [->|D];[exact U|].
  pose proof (Rest t ltac:(lia)) as W.
  apply (IH L0 (proj1 (WalkStop.wait _ _ H U W))). split;[lia|].
  split;[exact I|]. intros m B. apply Rest;lia.
Qed.
Theorem valid t u :
  DutTrace.legal start env snaps t -> flag (s t) 159120=true -> PtwRetire.latest snaps t u ->
  flag (s u) 160120=true /\ flag (s t) 159122=flag (s u) 160122.
Proof.
  intros L V B. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (flag (s t) 158920) eqn:I.
  - destruct B as [N [_ R]]. assert (u=t).
    { destruct (Nat.eq_dec u t);[assumption|]. pose proof (R t ltac:(lia)) as Z0.
      change (flag (s t) 158920=false) in Z0. congruence. }
    subst u. exact (current _ _ H (conj V I)).
  - destruct (WalkMissStep.swap d (s t) H V I) as (X & Y & F).
    pose proof (launched _ _ L (WalkActive.reply _ _ H V I) B) as A.
    destruct B as [N [J _]].
    destruct (Frame.at_edge _ _ _ _ (WalkOrigin.prefix _ _ _ _ u L ltac:(lia))) as [a E].
    destruct (pending a (s u) E A J) as [P G]. exact (conj P (eq_trans F (eq_sym G))).
Qed.
Theorem reply t u z :
  DutTrace.legal start env snaps t -> flag (s t) 159120=true -> PtwRetire.latest snaps t u ->
  (flag (s u) 160122=false ->
    bitSlice (word (s u) 329866) 12 32=PtwPage.translate (bitSlice z 65 97) (bitSlice z 0 32) (WalkIdle.req (s u))) ->
  PtwDelivered.reply (s t) z.
Proof.
  intros L V B D F. destruct (valid _ _ L V B) as [G E].
  destruct (PtwLookup.delivered _ _ _ _ _ L V B) as [X Y].
  destruct B as [N _].
  destruct (Frame.at_edge _ _ _ _ (WalkOrigin.prefix _ _ _ _ u L ltac:(lia))) as [a H].
  rewrite E in F. change (word (s t) 160128=WalkIdle.req (s u)) in X. change (word (s t) 177165=word (s u) 160125) in Y. rewrite X,Y,(ppn a (s u) H G F). exact (D F).
Qed.
End Trace.
End PtwLookupValid.
