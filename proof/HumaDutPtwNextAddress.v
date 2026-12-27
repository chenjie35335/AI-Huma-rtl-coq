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
Import PtwVpn.
Module PtwAddress.
Definition l1 st := flag st 177473.
Definition l0 st := flag st 177474.
Definition grant st := flag st 177408.
Definition addr st := if l1 st then root st *1024 + vpn st/1024
                else if l0 st then ppn st *1024 + vpn st mod 1024 else 0.
Definition issue st := l1 st || l0 st.
Definition accepted st := grant st && issue st.
Definition selected st := if accepted st then addr st * 4 else grant_addr st.

Section Gates.
Variables d st : State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma inactive k p0 n q f t j w v :
  row_at cells p0 n = Some (assignment k w (VExprCond (node q) (node f) (node t))) ->
  0<w -> input_at f 8 j -> B q false -> good d st w (node t) v -> good d st w (node k) v.
Proof.
  intros Row W I Q [X T]. destruct (U _ _ _ I) as [u R].
  split;[exact X|]. apply (compute _ _ H _ _ _ _ _ _ Row).
  apply Pack.resize_same; [exact W|exact X|].
  unfold ev,node in T|-*. cbn [evalExpr].
  unfold PhysicalGuard.read in Q. unfold rd in R.
  change (rd d st t = value w v) in T. unfold rd in T. rewrite R,Q,T. reflexivity.
Qed.
Lemma t1 : B 177473 (l1 st).
Proof. exact (tap_bit _ _ H 177473 807 424 ltac:(vm_compute;auto)). Qed.
Lemma t0 : B 177474 (l0 st).
Proof. exact (tap_bit _ _ H 177474 807 425 ltac:(vm_compute;auto)). Qed.
Lemma ack : B 223293 (accepted st).
Proof.
  assert (A:B 328497 (l0 st)).
  { apply (compute d st H 328497 1 808 68
      (VExprCond (node 177474) (RV.lit 1 1) (RV.lit 1 0)) _ ltac:(vm_compute;reflexivity)).
    pose proof t0 as T. unfold ev,node,RV.resize,RV.cast. cbn [evalExpr].
    unfold PhysicalGuard.read in T. rewrite T. destruct (l0 st);reflexivity. }
  assert (C:B 328500 (issue st)).
  { apply (compute d st H 328500 1 808 518
      (VExprCond (node 177473) (RV.lit 1 1) (node 328498)) _ ltac:(vm_compute;reflexivity)).
    pose proof t1 as T. unfold ev,node,RV.resize,RV.cast. cbn [evalExpr].
    unfold PhysicalGuard.read in T. rewrite T. unfold issue.
    destruct (l1 st) eqn:L.
    - pose proof (tap_bit _ _ H 328498 808 228 ltac:(vm_compute;auto)) as F.
      unfold PhysicalGuard.read in F. rewrite F. reflexivity.
    - pose proof (pass d st H U 328498 808 228 177473 381109 328497 8 513 _
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) T A) as F.
      unfold PhysicalGuard.read in F. rewrite F. destruct (l0 st);reflexivity. }
  exact (land d st H 223293 809 570 (node 177408) (node 328500) (grant st) (issue st)
    ltac:(vm_compute;reflexivity) (tap_bit _ _ H 177408 809 224 ltac:(vm_compute;auto)) C).
Qed.
Definition highbits := join 30 10 (node 177470) (tap_expr 10 (Tap 177465 20 (Some 10) 808 519)).
Definition lowbits := join 30 10 (node 271568) (node 177472).
Lemma index_word z : rd d st 364258 = value 10 z -> word st 271569 = 0 ->
  good d st 30 (node 328499) (addr st).
Proof.
  intros Z0 L. pose proof t1 as T. unfold addr.
  assert (A:row_at cells 809 77 = Some (assignment 328499 30
    (VExprCond (node 177473) highbits (node 328496)))) by (vm_compute;reflexivity).
  destruct (l1 st).
  - exact (LoadLogic.mux d st H _ _ _ _ 177473 highbits (node 328496) true _ _ A ltac:(lia) T
      (top_word d st H) (PhysicalPc.get _ _ H 328496 30 808 981 ltac:(vm_compute;auto))).
  - pose proof (PtwVpn.append d st (node 271568) (node 177472) _ _
      (PhysicalPc.get _ _ H 271568 20 874 316 ltac:(vm_compute;auto))
      (low_vpn d st H L z Z0)) as X.
    pose proof (LoadLogic.mux d st H 328495 808 961 30 177474 lowbits (RV.lit 30 0) _ _ 0
      ltac:(vm_compute;reflexivity) ltac:(lia) t0 X ltac:(split;[lia|reflexivity])) as V.
    pose proof (inactive 328496 808 981 177473 381108 328495 512 30 _
      ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) T V) as M.
    exact (LoadLogic.mux d st H _ _ _ _ 177473 highbits (node 328496) false _ _ A ltac:(lia) T
      (top_word d st H) M).
Qed.
Lemma address z : rd d st 364258 = value 10 z -> word st 271569 = 0 ->
  event_addr st = selected st.
Proof.
  intros Z0 L. destruct (index_word z Z0 L) as [W V].
  assert (T:good d st 32 (join 32 2 (node 328499) (RV.lit 2 0)) (addr st*4)).
  { split; [lia|]. pose proof (join_value d st 30 2 (node 328499) (RV.lit 2 0)
     (addr st) 0 ltac:(lia) ltac:(lia) V eq_refl) as Y.
    unfold parts in Y. rewrite (Z.mod_small _ _ W),Z.shiftl_mul_pow2 in Y by lia.
    change (0 mod 2^2) with 0 in Y. rewrite Z.lor_0_r in Y. exact Y. }
  pose proof (LoadLogic.mux d st H 341012 810 71 32 223293
    (join 32 2 (node 328499) (RV.lit 2 0)) (node 232764) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) ack T
    (PhysicalPc.get _ _ H 232764 32 846 798 ltac:(vm_compute;auto))) as Y.
  destruct Y as [_ Y]. change (rd d st 341012 = value 32 (selected st)) in Y.
  rewrite (proj1 (typed _ _ H 810 71 341012 32 ltac:(vm_compute;auto))) in Y.
  unfold event_addr,word. rewrite Y. reflexivity.
Qed.
End Gates.

Theorem granted start env snaps j :
  DutTrace.legal start env snaps (S j) ->
  let st := fst (snaps (S j)) in
  event_addr st = if grant st && (l1 st || l0 st) then
    (if l1 st then (root st*1024+vpn st/1024)*4
     else (page_of (saved_raw st)*1024+vpn st mod 1024)*4)
    else grant_addr st.
Proof.
  intro L. intro st.
  destruct (DutInput.at_edge _ _ _ _ L) as [d [H [K Q]]].
  assert (U:routed d st).
  { intros f i n T. unfold input_at in T.
    destruct (row_at inputs i n) as [[h w b ad e]|] eqn:Y; [|contradiction].
    destruct ad;[contradiction|]. change (h=f) in T. subst f.
    destruct (Q _ _ _ Y) as [u [_ X]]. eexists. exact (eq_trans (K _ _ _ Y) X). }
  assert (I:row_at inputs 0 1872 = Some (RV.Eqn 364258 10 false None
     (RV.resize 10 (RV.lit 1 0)))) by (vm_compute;reflexivity).
  destruct (Q _ _ _ I) as [z [_ Z0]].
  rewrite (address d st H U z (eq_trans (K _ _ _ I) Z0) (PtwLevel.bottom _ _ _ _ L)).
  unfold selected,accepted,issue,addr.
  pose proof (proj1 (PtwReg.history _ _ _ _ L)) as E. fold st in E. rewrite E.
  destruct (grant st),(l1 st),(l0 st);reflexivity.
Qed.
End PtwAddress.
