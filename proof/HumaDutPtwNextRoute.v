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
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
Module PtwRoute.
Definition port_addr st := word st 177404.
Definition index st := word st 328499.
Section Memory.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st) (G:grant st=true).
Lemma owner : rd d st 328689 = value 2 2.
Proof.
  pose proof (PhysicalPc.get _ _ H 328689 2 809 76 ltac:(vm_compute;auto)) as A.
  pose proof (equal _ _ H 177408 809 224 2 (node 328689) (RV.lit 2 2) _ 2
    ltac:(vm_compute;reflexivity) A ltac:(split;[lia|reflexivity])) as B.
  pose proof (ReadRoute.bit_value _ _ _ _ B) as E. fold (grant st) in E.
  rewrite G in E. symmetry in E. apply Z.eqb_eq in E. rewrite <-E at 2. exact (proj2 A).
Qed.
Lemma grant_issues : issue st = true.
Proof.
  pose proof (tap_bit _ _ H 177397 521 134 ltac:(vm_compute;auto)) as A.
  assert (Y:row_at cells 809 76 = Some (assignment 328689 2
    (VExprCond (node 177397) (RV.lit 2 1) (node 328688)))) by (vm_compute;reflexivity).
  pose proof owner as O.
  destruct (flag st 177397).
  - destruct (LoadLogic.mux _ _ H _ _ _ _ 177397 (RV.lit 2 1) (node 328688) true 1 _ Y
       ltac:(lia) A ltac:(split;[lia|reflexivity])
       (PhysicalPc.get _ _ H 328688 2 808 980 ltac:(vm_compute;auto))) as [_ E].
    unfold ev,node in E. cbn [evalExpr] in E. unfold rd in O. rewrite O in E. discriminate.
  - pose proof (tap_bit _ _ H 177399 808 804 ltac:(vm_compute;auto)) as M.
    pose proof (LoadLogic.mux _ _ H 328687 808 960 2 177399 (RV.lit 2 2) (RV.lit 2 0)
       _ 2 0 ltac:(vm_compute;reflexivity) ltac:(lia) M
       ltac:(split;[lia|reflexivity]) ltac:(split;[lia|reflexivity])) as B.
    pose proof (inactive _ _ H U 328688 808 980 177397 381182 328687 586 2 _
      ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) A B) as C.
    destruct (LoadLogic.mux _ _ H _ _ _ _ 177397 (RV.lit 2 1) (node 328688) false 1 _ Y
       ltac:(lia) A ltac:(split;[lia|reflexivity]) C) as [_ E].
    unfold ev,node in E. cbn [evalExpr] in E. unfold rd in O. rewrite O in E.
    assert (N:PhysicalGuard.read d st 328500 (issue st)).
    { pose proof (tap_bit _ _ H 328500 808 518 ltac:(vm_compute;auto)) as S.
      pose proof (land d st H 223293 809 570 (node 177408) (node 328500) _ _
        ltac:(vm_compute;reflexivity) (grant_read _ _ H) S) as R.
      pose proof (ReadRoute.bit_value _ _ _ _ R) as Eq.
      rewrite (ReadRoute.bit_value _ _ _ _ (ack _ _ H U)) in Eq.
      unfold accepted in Eq. rewrite G in Eq. cbn [andb] in Eq. now rewrite Eq. }
    pose proof (land d st H 177399 808 804 (node 328500) (node 177398) _ _
      ltac:(vm_compute;reflexivity) N (tap_bit _ _ H 177398 15 258 ltac:(vm_compute;auto))) as L.
    rewrite (ReadRoute.bit_value _ _ _ _ L) in E.
    destruct (issue st);[reflexivity|discriminate].
Qed.
Lemma aligned :
  good d st 32 (join 32 2 (node 328499) (RV.lit 2 0)) (index st * 4).
Proof.
  destruct (PhysicalPc.get _ _ H 328499 30 809 77 ltac:(vm_compute;auto)) as [W V].
  fold (index st) in W,V.
  split; [lia|]. pose proof (join_value d st 30 2 (node 328499) (RV.lit 2 0)
    (index st) 0 ltac:(lia) ltac:(lia) V eq_refl) as Y.
  unfold parts in Y. rewrite (Z.mod_small _ _ W),Z.shiftl_mul_pow2 in Y by lia.
  change (0 mod 2^2) with 0 in Y. rewrite Z.lor_0_r in Y. exact Y.
Qed.
Lemma actual_port : port_addr st = event_addr st.
Proof.
  pose proof owner as O.
  assert (A:PhysicalGuard.read d st 177400 true).
  { apply (compute _ _ H 177400 1 809 222 (VExprUniOp VUniOr (node 328689)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in O. rewrite O. reflexivity. }
  assert (B:PhysicalGuard.read d st 177407 false).
  { apply (compute _ _ H 177407 1 809 223 (VExprBinOp VBinEq (node 328689) (RV.lit 2 1))
      _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in O. rewrite O. reflexivity. }
  pose proof (LoadLogic.mux d st H 177401 809 568 32 177407 (node 330520)
    (join 32 2 (node 328499) (RV.lit 2 0)) false _ _ ltac:(vm_compute;reflexivity)
    ltac:(lia) B (PhysicalPc.get _ _ H 330520 32 504 760 ltac:(vm_compute;auto)) aligned) as D.
  destruct (LoadLogic.mux d st H 177404 810 69 32 177400 (node 177401) (node 282272)
    true _ _ ltac:(vm_compute;reflexivity) ltac:(lia) A D
    (PhysicalPc.get _ _ H 282272 32 795 186 ltac:(vm_compute;auto))) as [_ Y].
  pose proof (ack _ _ H U) as Ac. unfold accepted in Ac. rewrite G,grant_issues in Ac.
  destruct (LoadLogic.mux d st H 341012 810 71 32 223293
    (join 32 2 (node 328499) (RV.lit 2 0)) (node 232764) true _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) Ac aligned
    (PhysicalPc.get _ _ H 232764 32 846 798 ltac:(vm_compute;auto))) as [_ Z0].
  change (rd d st 177404 = value 32 (index st*4)) in Y.
  change (rd d st 341012 = value 32 (index st*4)) in Z0.
  rewrite (proj1 (typed _ _ H 810 69 177404 32 ltac:(vm_compute;auto))) in Y.
  rewrite (proj1 (typed _ _ H 810 71 341012 32 ltac:(vm_compute;auto))) in Z0.
  unfold port_addr,event_addr,word. rewrite Y,Z0. reflexivity.
Qed.
End Memory.
Theorem memory_route start env snaps k :
  DutTrace.legal start env snaps k ->
  let st:= fst (snaps k) in grant st=true -> issue st=true /\ port_addr st = event_addr st.
Proof.
  intros L st G. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
  exact (conj (grant_issues d st H U G) (actual_port d st H U G)).
Qed.
End PtwRoute.
