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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneTally HumaDutWbBase.
Module RobFree.
Import RobTally.
Definition free st := (128 - Done.count st) mod 256.
Definition room st i := (tally (offer st) i <? free st).
Definition grant := [223674;223677;223680;223683;223687;223690;223693;223696].
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Local Notation G := (good d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma capacity : G 8 (node 58663) (free st).
Proof.
  destruct (Done.count_value _ _ H) as [X A]. split; [apply Z.mod_pos_bound;lia|].
  apply (compute _ _ H 58663 8 8 986 (VExprBinOp VBinSub (RV.lit 8 128) (node 256600))
    _ ltac:(vm_compute;reflexivity)). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
  unfold ev in A. rewrite A.
  change (value 8 (Z.land (((128 - Done.count st mod 2^8) mod 2^8) mod 2^8) (Z.ones 8))
          = value 8 ((128-Done.count st) mod 2^8)).
  rewrite Z.land_ones, !Z.mod_mod, (Z.mod_small _ _ X) by lia. reflexivity.
Qed.
Definition low8 k p n := Tap k 32 (Some 0) p n.
Lemma small i k p n : (i<8)%nat -> located p n k 32 ->
  G 32 (node k) (tally (offer st) i) ->
  G 8 (tap_expr 8 (low8 k p n)) (tally (offer st) i).
Proof.
  intros I L [_ V].
  assert (P:proper 8 (low8 k p n)) by (split;[exact L|cbn [low8 offset size];lia]).
  pose proof (good_tap d st H 8 _ ltac:(lia) P) as X.
  assert (E: pick st 8 (low8 k p n) = tally (offer st) i).
  { change (bitSlice (word st k) 0 8 = tally (offer st) i).
    unfold word. rewrite (WbBase.observed_pin d st k 32 _ V).
    change (bitSlice (tally (offer st) i) 0 8 = tally (offer st) i).
    rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r.
    apply Z.mod_small. pose proof (range (offer st) i). lia. }
  now rewrite E in X.
Qed.
Lemma granted i p n e :
  row_at cells p n = Some (eqn (nth i grant 0) (VExprBinOp VBinLt e (node 58663))) ->
  G 8 e (tally (offer st) i) -> B (nth i grant 0) (room st i).
Proof.
  intros T [Y V]. destruct capacity as [X A].
  apply (compute _ _ H _ _ _ _ _ _ T). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
  unfold ev in A,V. rewrite V,A.
  change (value 1 (Z.land ((Z.b2z ((tally (offer st) i mod 2^8) <? (free st mod 2^8)) mod 2) mod 2) 1) =
    value 1 (Z.b2z (room st i))).
  rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y). unfold room. destruct (_ <? _);reflexivity.
Qed.
Lemma grants : forall i, (i<8)%nat -> B (nth i grant 0) (room st i).
Proof.
  pose proof (granted 0 32 480 (RV.lit 8 0) ltac:(vm_compute;reflexivity)
    ltac:(split;[cbn;lia|reflexivity])) as G0.
  pose proof (sum d st H (offer st) 0 (RV.lit 32 0) 223675 223676 17 240 32 ltac:(lia)
    ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(split;[cbn;lia|reflexivity])
    (offer_node d st H 0 223675 214 ltac:(lia) ltac:(vm_compute;reflexivity))) as A0.
  pose proof (granted 1 67 429 (tap_expr 8 (low8 223676 17 240))
    ltac:(vm_compute;reflexivity) (small 1 223676 17 240 ltac:(lia) ltac:(vm_compute;auto) A0)) as G1.
  pose proof (sum d st H (offer st) 1 (node 223676) 223678 223679 67 430 32 ltac:(lia)
    ltac:(lia) ltac:(vm_compute;reflexivity) A0
    (offer_node d st H 1 223678 215 ltac:(lia) ltac:(vm_compute;reflexivity))) as A1.
  pose proof (granted 2 102 748 (tap_expr 8 (low8 223679 67 430))
    ltac:(vm_compute;reflexivity) (small 2 223679 67 430 ltac:(lia) ltac:(vm_compute;auto) A1)) as G2.
  pose proof (sum d st H (offer st) 2 (node 223679) 223681 223682 102 749 32 ltac:(lia)
    ltac:(lia) ltac:(vm_compute;reflexivity) A1
    (offer_node d st H 2 223681 216 ltac:(lia) ltac:(vm_compute;reflexivity))) as A2.
  pose proof (granted 3 107 152 (tap_expr 8 (low8 223682 102 749))
    ltac:(vm_compute;reflexivity) (small 3 223682 102 749 ltac:(lia) ltac:(vm_compute;auto) A2)) as G3.
  pose proof (sum d st H (offer st) 3 (node 223682) 223685 223686 107 153 32 ltac:(lia)
    ltac:(lia) ltac:(vm_compute;reflexivity) A2
    (offer_node d st H 3 223685 217 ltac:(lia) ltac:(vm_compute;reflexivity))) as A3.
  pose proof (granted 4 113 108 (tap_expr 8 (low8 223686 107 153))
    ltac:(vm_compute;reflexivity) (small 4 223686 107 153 ltac:(lia) ltac:(vm_compute;auto) A3)) as G4.
  pose proof (sum d st H (offer st) 4 (node 223686) 223688 223689 113 109 32 ltac:(lia)
    ltac:(lia) ltac:(vm_compute;reflexivity) A3
    (offer_node d st H 4 223688 218 ltac:(lia) ltac:(vm_compute;reflexivity))) as A4.
  pose proof (granted 5 117 563 (tap_expr 8 (low8 223689 113 109))
    ltac:(vm_compute;reflexivity) (small 5 223689 113 109 ltac:(lia) ltac:(vm_compute;auto) A4)) as G5.
  pose proof (sum d st H (offer st) 5 (node 223689) 223691 223692 117 564 32 ltac:(lia)
    ltac:(lia) ltac:(vm_compute;reflexivity) A4
    (offer_node d st H 5 223691 219 ltac:(lia) ltac:(vm_compute;reflexivity))) as A5.
  pose proof (granted 6 120 262 (tap_expr 8 (low8 223692 117 564))
    ltac:(vm_compute;reflexivity) (small 6 223692 117 564 ltac:(lia) ltac:(vm_compute;auto) A5)) as G6.
  pose proof (sum d st H (offer st) 6 (node 223692) 223694 223695 120 263 32 ltac:(lia)
    ltac:(lia) ltac:(vm_compute;reflexivity) A5
    (offer_node d st H 6 223694 220 ltac:(lia) ltac:(vm_compute;reflexivity))) as A6.
  pose proof (granted 7 123 588 (tap_expr 8 (low8 223695 120 263))
    ltac:(vm_compute;reflexivity) (small 7 223695 120 263 ltac:(lia) ltac:(vm_compute;auto) A6)) as G7.
  intros i I. do 8 (destruct i; [assumption|]). lia.
Qed.
End Circuit.
End RobFree.
