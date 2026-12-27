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
Module WalkBare.
Definition satp := Tap 235481 32 (Some 31) 848 840.
Definition bypass st := word st 235493 = 3 \/ (pick st 1 satp =? 1) = false.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Hypotheses (V:flag st 160114 = true) (M:bypass st).
Lemma live : B 160114 true.
Proof. rewrite <- V. exact (tap_bit _ _ H 160114 360 168 ltac:(vm_compute;auto)). Qed.
Lemma identity : B 160081 true.
Proof.
  assert (P : B 159993 (word st 235493 =? 3)).
  { apply (compute _ _ H 159993 1 8 898 (VExprBinOp VBinEq (node 235493) (RV.lit 2 3)) _
      ltac:(vm_compute;reflexivity)).
    destruct (PhysicalPc.get d st H 235493 2 848 852 ltac:(vm_compute;auto)) as [K X].
    unfold ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold rd in X. rewrite X.
    assert (word st 235493=0 \/ word st 235493=1 \/ word st 235493=2 \/ word st 235493=3)
      as [-> | [-> | [-> | ->]]] by lia;reflexivity. }
  assert (S : B 159994 (negb (pick st 1 satp =? 1))).
  { apply (compute _ _ H 159994 1 8 931 (VExprUniOp VUniNot (tap_expr 1 satp)) _
      ltac:(vm_compute;reflexivity)).
    pose proof (RobFlags.bit_at _ _ H satp ltac:(vm_compute;repeat constructor;discriminate)) as X.
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in X.
    rewrite X. destruct (pick st 1 satp =? 1);reflexivity. }
  pose proof (CsrIrq.lor _ _ H 159995 32 444 159993 159994 _ _ ltac:(vm_compute;reflexivity) P S) as A.
  assert (E : (word st 235493 =? 3) || negb (pick st 1 satp =? 1) = true).
  { destruct M as [X|X];rewrite X;[reflexivity|apply orb_true_r]. }
  rewrite E in A. exact (CsrIrq.land _ _ H 160081 360 596 160114 159995 _ _ ltac:(vm_compute;reflexivity) live A).
Qed.
Lemma signals : B 160120 true /\ B 160122 false /\ B 160124 true.
Proof.
  assert (Z0 : good d st 1 (RV.lit 1 0) (Z.b2z false)) by (split;[cbn;lia|reflexivity]).
  assert (Z1 : good d st 1 (RV.lit 1 1) (Z.b2z true)) by (split;[cbn;lia|reflexivity]).
  pose proof (ReadTree.select_bit _ _ H 329714 451 214 160081 (RV.lit 1 0) (node 329868)
    true false _ ltac:(vm_compute;reflexivity) identity Z0
    (ReadTree.good_bit _ _ _ _ (tap_bit _ _ H 329868 447 576 ltac:(vm_compute;auto)))) as X.
  pose proof (ReadTree.select_bit _ _ H 329869 451 213 160081 (RV.lit 1 1) (node 329851)
    true true _ ltac:(vm_compute;reflexivity) identity Z1
    (ReadTree.good_bit _ _ _ _ (tap_bit _ _ H 329851 447 575 ltac:(vm_compute;auto)))) as Y.
  unfold PhysicalGuard.read in X,Y.
  assert (G : B 160118 true).
  { apply (compute _ _ H 160118 1 451 938 (VExprBinOp VBinEq (join 2 1 (node 329714) (node 329869)) (RV.lit 2 1)) _
      ltac:(vm_compute;reflexivity)).
    unfold ev,RV.resize,join,RV.cast,node. cbn [evalExpr]. rewrite X,Y. reflexivity. }
  assert (F : B 160121 false).
  { apply (compute _ _ H 160121 1 451 939 (VExprBinOp VBinEq (join 2 1 (node 329714) (node 329869)) (RV.lit 2 2)) _
      ltac:(vm_compute;reflexivity)).
    unfold ev,RV.resize,join,RV.cast,node. cbn [evalExpr]. rewrite X,Y. reflexivity. }
  pose proof (CsrIrq.lor _ _ H 160119 453 18 160118 160121 _ _ ltac:(vm_compute;reflexivity) G F) as K.
  pose proof (CsrIrq.land _ _ H 160120 455 305 160114 160119 _ _ ltac:(vm_compute;reflexivity) live K) as T.
  pose proof (CsrIrq.land _ _ H 160122 453 19 160114 160121 _ _ ltac:(vm_compute;reflexivity) live F) as U.
  assert (N : B 160123 true).
  { apply (compute _ _ H 160123 1 455 308 (VExprUniOp VUniNot (node 160122)) _
      ltac:(vm_compute;reflexivity)).
    unfold ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold PhysicalGuard.read in U. rewrite U. reflexivity. }
  exact (conj T (conj U (CsrIrq.land _ _ H 160124 457 165 160120 160123 _ _ ltac:(vm_compute;reflexivity) T N))).
Qed.
Lemma measured k w p n x :
  located p n k w -> good d st w (node k) x -> word st k = x.
Proof.
  intros L [_ Y]. change (rd d st k = value w x) in Y.
  rewrite (proj1 (typed _ _ H _ _ _ _ L)) in Y. unfold word. rewrite Y. reflexivity.
Qed.
Import ArbBus.
Lemma ppn : word st 160125 = word st 158937.
Proof.
  pose proof (evaluate d st (Cat (Wire 20 (Tap 158937 20 None 110 171)) (Zero 12))
    H ltac:(vm_compute;repeat constructor;discriminate)) as A.
  pose proof (PhysicalPc.get d st H 329853 32 447 577 ltac:(vm_compute;auto)) as R.
  pose proof (mux d st H 329866 451 215 32 160081 (join 32 12 (node 158937) (RV.lit 12 0))
    (node 329853) true (parts (word st 158937) 0 20 12) (word st 329853)
    ltac:(vm_compute;reflexivity) ltac:(lia) identity A R) as X.
  pose proof (measured 329866 32 451 215 _ ltac:(vm_compute;auto) X) as P.
  pose proof (good_tap d st H 20 (Tap 329866 32 (Some 12) 451 215) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate)) as W.
  assert (Z0 : good d st 20 (RV.lit 20 0) 0) by (split;[cbn;lia|reflexivity]).
  pose proof (mux d st H 160125 461 8 20 160124 (tap_expr 20 (Tap 329866 32 (Some 12) 451 215)) (RV.lit 20 0)
    true _ 0 ltac:(vm_compute;reflexivity) ltac:(lia) (proj2 (proj2 signals)) W Z0) as Y.
  pose proof (measured 160125 20 461 8 _ ltac:(vm_compute;auto) Y) as T.
  change (word st 160125 = bitSlice (word st 329866) 12 32) in T.
  rewrite T,P, bitSlice_alt by lia.
  unfold bitSlice', parts. rewrite Z.mod_0_l,Z.lor_0_r,Z.shiftl_mul_pow2,Z.div_mul by lia.
  change ((word st 158937 mod 2^20) mod 2^20 = word st 158937).
  rewrite Z.mod_mod by lia. apply Z.mod_small.
  exact (proj1 (PhysicalPc.get d st H 158937 20 110 171 ltac:(vm_compute;auto))).
Qed.
Theorem response :
  word st 160125 = word st 158937 /\ flag st 160122=false /\ flag st 160120=true.
Proof.
  destruct signals as [X [Y _]]. exact (conj ppn (conj (ReadRoute.bit_value _ _ _ _ Y) (ReadRoute.bit_value _ _ _ _ X))).
Qed.
End Run.
End WalkBare.
