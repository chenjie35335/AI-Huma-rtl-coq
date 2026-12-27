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
  HumaDutPrfEdge HumaDutWalkNextBareMissMux.
Module WalkMissStep.
Definition steady st := flag st 158782 = false /\ flag st 158767 = false /\ flag st 261672 = true.
Definition reload st := if flag st 158920 then word st 330824 else word st 261664.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Hypothesis R:flag st 261672 = true.
Lemma hold : routed d st -> word st 330793 = word st 261671.
Proof.
  intro U.
  pose proof (tap_bit _ _ H 261672 866 1109 ltac:(vm_compute;auto)) as Q. rewrite R in Q.
  pose proof (WalkIdle.inv _ _ H 158923 14 135 261672 _ ltac:(vm_compute;reflexivity) Q) as N.
  pose proof (CsrIrq.land _ _ H 158925 58 50 158923 158924 _ _ ltac:(vm_compute;reflexivity) N
    (tap_bit _ _ H 158924 14 167 ltac:(vm_compute;auto))) as A.
  pose proof (CsrIrq.land _ _ H 158927 96 175 158925 158926 _ _ ltac:(vm_compute;reflexivity) A
    (tap_bit _ _ H 158926 14 114 ltac:(vm_compute;auto))) as D.
  pose proof (CsrIrq.land _ _ H 158929 485 37 158928 158927 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 158928 483 730 ltac:(vm_compute;auto)) D) as F.
  change (B 158929 (flag st 158928 && false)) in F. rewrite andb_false_r in F.
  pose proof (PhysicalPc.get d st H 261671 32 866 1108 ltac:(vm_compute;auto)) as P.
  pose proof (mux d st H 330783 486 757 32 158929 (node 160228) (node 261671)
    false (word st 160228) (word st 261671) ltac:(vm_compute;reflexivity) ltac:(lia) F
    (PhysicalPc.get d st H 160228 32 105 686 ltac:(vm_compute;auto)) P) as X.
  pose proof (tap_bit _ _ H 158922 482 382 ltac:(vm_compute;auto)) as G.
  destruct (flag st 158922).
  - exact (WalkBare.measured _ _ H 330793 32 500 360 _ ltac:(vm_compute;auto)
      (mux d st H 330793 500 360 32 158922 (node 261671) (node 330784)
       true (word st 261671) (word st 330784) ltac:(vm_compute;reflexivity) ltac:(lia) G P
       (PhysicalPc.get d st H 330784 32 492 245 ltac:(vm_compute;auto)))).
  - assert (Y : good d st 32 (node 330784) (word st 261671)).
    { split;[exact (proj1 P)|].
      apply (compute _ _ H 330784 32 492 245 (VExprCond (node 158922) (node 381856) (node 330783)) _
        ltac:(vm_compute;reflexivity)).
      apply resize_same;[lia|exact (proj1 P)|].
      destruct (U 381856 8%nat 1260%nat ltac:(vm_compute;reflexivity)) as [v V].
      destruct X as [_ E]. unfold ev,node. cbn [evalExpr].
      change (rd d st 330783 = value 32 (word st 261671)) in E.
      unfold PhysicalGuard.read in G. unfold rd in E,V. rewrite G,E,V. reflexivity. }
    exact (WalkBare.measured _ _ H 330793 32 500 360 _ ltac:(vm_compute;auto)
      (mux d st H 330793 500 360 32 158922 (node 261671) (node 330784)
       false (word st 261671) _ ltac:(vm_compute;reflexivity) ltac:(lia) G P Y)).
Qed.
Lemma latched : flag st 158920=true -> flag st 160114=true -> WalkBare.bypass st ->
  reload st = bitSlice (word st 261671) 12 32.
Proof.
  intros I T M. unfold reload. rewrite I.
  pose proof (tap_bit _ _ H 261672 866 1109 ltac:(vm_compute;auto)) as Q. rewrite R in Q.
  destruct (WalkBare.signals _ _ H T M) as [V [F _]].
  pose proof (CsrIrq.land _ _ H 158855 457 162 261672 160120 _ _ ltac:(vm_compute;reflexivity) Q V) as A.
  pose proof (WalkIdle.inv _ _ H 158874 455 306 160122 _ ltac:(vm_compute;reflexivity) F) as N.
  pose proof (CsrIrq.land _ _ H 158875 461 5 158855 158874 _ _ ltac:(vm_compute;reflexivity) A N) as G.
  pose proof (mux d st H 330824 464 824 20 158875 (node 160125) (node 261664)
    true (word st 160125) (word st 261664) ltac:(vm_compute;reflexivity) ltac:(lia) G
    (PhysicalPc.get d st H 160125 20 461 8 ltac:(vm_compute;auto))
    (PhysicalPc.get d st H 261664 20 866 1101 ltac:(vm_compute;auto))) as X.
  pose proof (good_tap d st H 20 (Tap 261671 32 (Some 12) 866 1108) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate)) as U.
  pose proof (good_tap d st H 20 (Tap 160228 32 (Some 12) 105 686) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate)) as W.
  pose proof (mux d st H 158937 110 171 20 261672
    (tap_expr 20 (Tap 261671 32 (Some 12) 866 1108)) (tap_expr 20 (Tap 160228 32 (Some 12) 105 686))
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) Q U W) as Y.
  rewrite (WalkBare.measured _ _ H 330824 20 464 824 _ ltac:(vm_compute;auto) X),
    (WalkBare.ppn _ _ H T M).
  exact (WalkBare.measured _ _ H 158937 20 110 171 _ ltac:(vm_compute;auto) Y).
Qed.
End Run.
Lemma clock st next :
  PrfEdge.timing st next -> steady st ->
  word next 261671 = word st 261671 /\ word next 261664 = reload st.
Proof.
  intros (d & a & H & U & Z0 & J & D) (K & I & R).
  pose proof (ArbBus.driven d st (ArbBus.Wire 105 (Tap 159068 105 None 543 771))
    330606 564 682 true H Z0 ltac:(certify_ff) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity)) as A.
  change (word st 330606 = word st 159068) in A.
  pose proof (Capture.capture _ _ _ J D 32 (Tap 261671 32 None 866 1108)
    (Tap 330606 105 (Some 72) 564 682) ltac:(certify_ff)) as P.
  pose proof (Capture.capture _ _ _ J D 20 (Tap 261664 20 None 866 1101)
    (Tap 330606 105 (Some 3) 564 682) ltac:(certify_ff)) as Q.
  change (word next 261671 = StqWrite.cut (word st 330606) 72 32) in P.
  change (word next 261664 = StqWrite.cut (word st 330606) 3 20) in Q.
  destruct (WalkMissMux.run _ _ H K I) as [X Y].
  rewrite P,Q,A,X,Y,(hold _ _ H R U). split;reflexivity.
Qed.
Lemma swap d st : observed d st -> flag st 159120 = true -> flag st 158920 = false ->
  word st 160128 = word st 261671 /\ word st 177165 = word st 261664 /\ flag st 159122 = false.
Proof.
  intros H V I.
  pose proof (tap_bit _ _ H 158920 14 166 ltac:(vm_compute;auto)) as N. rewrite I in N.
  pose proof (tap_bit _ _ H 159120 482 383 ltac:(vm_compute;auto)) as T. rewrite V in T.
  pose proof (mux d st H 159121 464 812 32 158920 (node 158865) (node 261671)
    false (word st 158865) (word st 261671) ltac:(vm_compute;reflexivity) ltac:(lia) N
    (PhysicalPc.get d st H 158865 32 461 2 ltac:(vm_compute;auto))
    (PhysicalPc.get d st H 261671 32 866 1108 ltac:(vm_compute;auto))) as B0.
  assert (Z0 : good d st 32 (RV.lit 32 0) 0) by (split;[cbn;lia|reflexivity]).
  pose proof (mux d st H 160128 483 720 32 159120 (node 159121) (RV.lit 32 0)
    true _ _ ltac:(vm_compute;reflexivity) ltac:(lia) T B0 Z0) as C.
  pose proof (mux d st H 177165 464 823 20 158920 (node 160125) (node 261664)
    false (word st 160125) (word st 261664) ltac:(vm_compute;reflexivity) ltac:(lia) N
    (PhysicalPc.get d st H 160125 20 461 8 ltac:(vm_compute;auto))
    (PhysicalPc.get d st H 261664 20 866 1101 ltac:(vm_compute;auto))) as Y.
  split;[exact (WalkBare.measured _ _ H 160128 32 483 720 _ ltac:(vm_compute;auto) C)|].
  split;[exact (WalkBare.measured _ _ H 177165 20 464 823 _ ltac:(vm_compute;auto) Y)|].
  exact (ReadRoute.bit_value d st _ _ (CsrIrq.land _ _ H 159122 482 381 158920 158866 _ _
    ltac:(vm_compute;reflexivity) N (tap_bit _ _ H 158866 480 5 ltac:(vm_compute;auto)))).
Qed.
End WalkMissStep.
