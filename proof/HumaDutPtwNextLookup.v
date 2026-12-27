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
Module PtwLookup.
Import WalkPhase WalkMissStep.
Section Local.
Variables d st:State.
Hypothesis H:observed d st.
Lemma idle : WalkIdle.hit st ->
  word st 160128=WalkIdle.req st /\ word st 177165=word st 160125.
Proof.
  intro I. split;[exact (WalkIdle.pc _ _ H I)|].
  pose proof (PhysicalPc.get d st H 160125 20 461 8 ltac:(vm_compute;auto)) as X.
  pose proof (PhysicalPc.get d st H 261664 20 866 1101 ltac:(vm_compute;auto)) as Y.
  pose proof (mux d st H 177165 464 823 20 158920 (node 160125) (node 261664)
    true (word st 160125) (word st 261664) ltac:(vm_compute;reflexivity) ltac:(lia) (WalkIdle.idle _ _ H I) X Y) as Z0.
  exact (WalkBare.measured _ _ H 177165 20 464 823 _ ltac:(vm_compute;auto) Z0).
Qed.
Lemma launched : active (ctrl st) -> flag st 158920=true -> reload st=word st 160125.
Proof.
  intros U I. unfold reload. rewrite I.
  pose proof (WalkStop.entry _ _ H U I) as P.
  pose proof (tap_bit _ _ H 158855 457 162 ltac:(vm_compute;auto)) as A.
  pose proof (tap_bit _ _ H 158874 455 306 ltac:(vm_compute;auto)) as N.
  pose proof (CsrIrq.land _ _ H 158858 461 4 158855 158874 _ _ ltac:(vm_compute;reflexivity) A N) as B.
  pose proof (CsrIrq.land _ _ H 158860 475 600 158858 158859 _ _ ltac:(vm_compute;reflexivity) B
    (tap_bit _ _ H 158859 473 632 ltac:(vm_compute;auto))) as C.
  pose proof (CsrIrq.land _ _ H 158877 480 4 158860 158876 _ _ ltac:(vm_compute;reflexivity) C
    (tap_bit _ _ H 158876 110 156 ltac:(vm_compute;auto))) as D.
  rewrite (ReadRoute.bit_value _ _ _ _ D),!andb_true_iff in P.
  destruct P as [[[R F] _] _].
  pose proof (CsrIrq.land _ _ H 158875 461 5 158855 158874 _ _ ltac:(vm_compute;reflexivity) A N) as G.
  rewrite R,F in G.
  pose proof (mux d st H 330824 464 824 20 158875 (node 160125) (node 261664)
    true (word st 160125) (word st 261664) ltac:(vm_compute;reflexivity) ltac:(lia) G
    (PhysicalPc.get d st H 160125 20 461 8 ltac:(vm_compute;auto))
    (PhysicalPc.get d st H 261664 20 866 1101 ltac:(vm_compute;auto))) as X.
  exact (WalkBare.measured _ _ H 330824 20 464 824 _ ltac:(vm_compute;auto) X).
Qed.
End Local.
Section Trace.
Variables (start:State) (env:nat->State) (snaps:nat->IFF).
Let s:=fun t=>fst (snaps t).
Lemma stored t u :
  DutTrace.legal start env snaps t -> active (phase (s t)) -> PtwRetire.latest snaps t u ->
  word (s t) 261671=WalkIdle.req (s u) /\ word (s t) 261664=word (s u) 160125.
Proof.
  induction t as [|t IH];intros L A (N & I & Rest);[lia|].
  destruct (WalkLive.active_step _ _ _ _ L A) as (P & R & U).
  pose proof (DutEdge.previous _ _ _ _ L) as L0.
  destruct (Frame.at_edge _ _ _ _ L0) as [d H].
  destruct (WalkStop.clear _ _ H U) as [J K].
  pose proof (PrfEdge.running _ _ _ _ L R) as T.
  change (flag (s u) 158920=true) in I.
  assert (Q:(u<=t)%nat).
  { assert (X:flag (s (S t)) 158920=false).
    { destruct (Frame.at_edge _ _ _ _ L) as [a Y]. rewrite (WalkStop.idle a (s (S t)) Y).
      apply Z.eqb_neq. exact (proj1 A). }
    destruct (Nat.eq_dec u (S t)) as [->|];[rewrite I in X;discriminate|lia]. }
  destruct (Nat.eq_dec u t) as [->|D].
  - destruct (WalkActive.launch _ _ H U I) as (V & _).
    destruct (clock (s t) (s (S t)) T (conj K (conj J V))) as [X Y].
    rewrite X,Y,(launched d (s t) H U I). unfold WalkIdle.req. change (flag (s t) 261672=true) in V.
    rewrite V. split;reflexivity.
  - pose proof (Rest t ltac:(lia)) as W.
    pose proof (proj1 (WalkStop.wait _ _ H U W)) as A0.
    pose proof (proj1 (WalkLive.occupied _ _ _ _ L0 P A0)) as V.
    destruct (clock (s t) (s (S t)) T (conj K (conj J V))) as [X Y].
    rewrite X,Y. unfold reload. change (flag (s t) 158920=false) in W. rewrite W.
    apply (IH L0 A0). split;[lia|]. split;[exact I|]. intros m B. apply Rest;lia.
Qed.
Lemma delivered t u :
  DutTrace.legal start env snaps t -> flag (s t) 159120=true -> PtwRetire.latest snaps t u ->
  word (s t) 160128=WalkIdle.req (s u) /\ word (s t) 177165=word (s u) 160125.
Proof.
  intros L V B. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (flag (s t) 158920) eqn:I.
  - destruct B as [N [_ R]]. assert (u=t).
    { destruct (Nat.eq_dec u t);[assumption|]. pose proof (R t ltac:(lia)) as Z0.
      change (flag (s t) 158920=false) in Z0. congruence. }
    subst u. exact (idle _ _ H (conj V I)).
  - destruct (swap d (s t) H V I) as (X & Y & F).
    rewrite X,Y. exact (stored _ _ L (WalkActive.reply _ _ H V I) B).
Qed.
End Trace.
End PtwLookup.
