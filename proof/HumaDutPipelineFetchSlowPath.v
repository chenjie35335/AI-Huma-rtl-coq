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
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutReadRoute HumaDutArbBus HumaDutReadTree.
From Huma Require Import HumaDutPtwNextThreshold HumaDutPtwNextAddress HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextSelect.
From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutPtwNextPacked HumaDutPtwNextSelectCheck
  HumaDutWalkNextBarePhase HumaDutWalkNextBareIdle HumaDutPtwNextLookupRecords.
From Huma Require Import HumaDutPtwNextPpn HumaDutPtwNextResult HumaDutPtwNextPayload
  HumaDutPtwNextAligned HumaDutPtwNextObserved HumaDutPtwNextKeep HumaDutPtwNextValid
  HumaDutPtwNextPage HumaDutPtwNextDirect.
From Huma Require HumaWalkChecker.
From Huma Require Import HumaDutCsrIrq HumaDutPtwNextTranslated.
From Huma Require Import HumaDutPtwNextCanonical HumaDutSelect HumaDutPtwNextReady.
From Huma Require Import HumaDutPtwNextBypass.
Module PipelineFetchSlowPath.
Definition request:=Tap 330097 60 (Some 58) 119 290.
Definition controls st:=
 flag st 160081=false /\ flag st 160082=false /\ flag st 160083=false /\
 flag st 160114=true /\ flag st 160023=false /\ pick st 1 request=1 /\ flag st 159374=true.
Section Local.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation B:=(PhysicalGuard.read d st).
Local Notation F:=(flag st).
Local Notation G:=(good d st).
Lemma conditions:F 329870=true -> controls st.
Proof.
  intro A0.
  destruct (PtwDirect.miss _ _ H 329870 391 749 160081 329860 360 596 389 153
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A0) as [N160081 A1].
  pose proof (PtwDirect.skip _ _ H U 329860 389 153 160081 381579 329859 983 360 596 387 269
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) N160081 A1) as A2.
  destruct (PtwDirect.miss _ _ H 329859 387 269 160082 329842 360 597 385 2
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A2) as [N160082 A3].
  pose proof (PtwDirect.skip _ _ H U 329842 385 2 160081 381569 329841 973 360 596 383 840
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) N160081 A3) as A4.
  pose proof (PtwDirect.skip _ _ H U 329841 383 840 160082 381568 329840 972 360 597 381 662
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) N160082 A4) as A5.
  destruct (PtwDirect.miss _ _ H 329840 381 662 160083 329722 360 598 380 515
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A5) as [N160083 A6].
  pose proof (PtwDirect.skip _ _ H U 329722 380 515 160081 381488 329721 892 360 596 378 365
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) N160081 A6) as A7.
  pose proof (PtwDirect.skip _ _ H U 329721 378 365 160082 381487 329720 891 360 597 365 297
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) N160082 A7) as A8.
  pose proof (PtwDirect.skip _ _ H U 329720 365 297 160083 381486 329719 890 360 598 361 1
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) N160083 A8) as A9.
  pose proof (ReadTree.select_bit _ _ H 329719 361 1 160114 (node 330094) (RV.lit 1 0)
    _ _ false ltac:(vm_compute;reflexivity) (tap_bit _ _ H 160114 360 168 ltac:(vm_compute;auto))
    (ReadTree.good_bit _ _ _ _ (tap_bit _ _ H 330094 156 333 ltac:(vm_compute;auto)))
    ltac:(split;[cbn;lia|reflexivity])) as V.
  rewrite (ReadRoute.bit_value _ _ _ _ V) in A9. destruct (F 160114) eqn:Run;[|discriminate].

  rename A9 into R. clear A0 A1 A2 A3 A4 A5 A6 A7 A8 V.
  destruct (PtwDirect.miss _ _ H 330094 156 333 160023 330086 124 355 133 603
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) R) as [X K].
  pose proof (PtwDirect.skip _ _ H U 330086 133 603 160023 381737 330085 1141 124 355 131 190
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) X K) as T.
  set (t:=Tap 330097 60 (Some 58) 119 290).
  pose proof (RobFlags.bit_at _ _ H t ltac:(unfold t;vm_compute;repeat constructor;discriminate)) as A.
  pose proof (tap_bit _ _ H 330058 129 885 ltac:(vm_compute;auto)) as B0.
  assert (V:B 330085 (if pick st 1 t =? 1 then F 330058 else false)).
  { apply (compute _ _ H 330085 1 131 190 (VExprCond (tap_expr 1 t) (node 330058) (RV.lit 1 0)) _ ltac:(unfold t;vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in A. unfold PhysicalGuard.read in B0.
    rewrite A,B0. destruct (pick st 1 t =? 1) eqn:D,(F 330058);reflexivity. }
  rewrite (ReadRoute.bit_value _ _ _ _ V) in T.
  destruct (pick st 1 t =? 1) eqn:D;[|discriminate].
  pose proof (PtwDirect.skip _ _ H U 330058 129 885 160023 381720 330057 1124 124 355 124 357
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) X T) as Y.
  pose proof (ReadTree.select_bit _ _ H 330056 122 279 159374 (RV.lit 1 1) (RV.lit 1 0)
    _ true false ltac:(vm_compute;reflexivity) (tap_bit _ _ H 159374 119 291 ltac:(vm_compute;auto))
    ltac:(split;[cbn;lia|reflexivity]) ltac:(split;[cbn;lia|reflexivity])) as M.
  pose proof (ReadRoute.bit_value _ _ _ _
    (mux_value _ _ H 330057 1 124 357 (tap_expr 1 t) 330056 381719
      (Z.b2z (if F 159374 then true else false)) ltac:(unfold t;vm_compute;reflexivity)
      ltac:(lia) ltac:(destruct (F 159374);cbn;lia) A M
      (U 381719 8%nat 1123%nat ltac:(vm_compute;reflexivity)))) as N.
  rewrite N in Y. destruct (F 159374) eqn:E;[|discriminate].

  exact (conj N160081 (conj N160082 (conj N160083 (conj Run (conj X (conj (proj1 (Z.eqb_eq _ _) D) E)))))).
Qed.
Lemma chosen w k p n c a f m v: row_at cells p n=Some (assignment k w (VExprCond c (node a) (node f))) ->
 input_at f 8 m -> 0<w -> ev d st c=value 1 1 -> G w (node a) v -> G w (node k) v.
Proof.
 intros R I W C [V E]. split;[exact V|].
 exact (mux_value _ _ H _ _ _ _ _ _ _ _ R W V C E (U _ _ _ I)).
Qed.
Lemma on_zero w k p n c a v: row_at cells p n=Some (assignment k w (VExprCond c (node a) (RV.lit w 0))) ->
 0<w -> ev d st c=value 1 1 -> G w (node a) v -> G w (node k) v.
Proof.
 intros R W C [V E]. split;[exact V|]. apply (compute _ _ H _ _ _ _ _ _ R).
 apply Pack.resize_same;[exact W|exact V|]. unfold ev,node. cbn [evalExpr]. unfold ev,node in E. cbn [evalExpr] in E.
 unfold ev in C. rewrite C,E. reflexivity.
Qed.
End Local.
End PipelineFetchSlowPath.
