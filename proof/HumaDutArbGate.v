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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
Module ArbGate.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma tag a c p :
  0<=a<128 -> valid c -> drives (cmp p) 1 (tag_test a c) ->
  B (id (cmp p)) (word st (id (address c)) =? a).
Proof.
  intros A [_ [T _]] E. destruct (PhysicalPc.get _ _ H _ _ _ _ T) as [X V].
  set (x:=word st (id (address c))) in *. change (0<=a<2^7) in A.
  apply (compute _ _ H _ _ _ _ _ _ E).
  unfold tag_test. destruct (a =? 0) eqn:Q.
  - apply Z.eqb_eq in Q. subst a.
    unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in V. rewrite V.
    change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (x mod 2^7 =? 0)))) =
      value 1 (Z.b2z (x =? 0))).
    rewrite (Z.mod_small _ _ X). destruct (_ =? _);reflexivity.
  - unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in V. rewrite V.
    change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (x mod 2^7 =? a mod 2^7)))) =
      value 1 (Z.b2z (x =? a))).
    rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ A). destruct (x =? a);reflexivity.
Qed.
Lemma gate_value a c p :
  0<=a<128 -> valid c -> stage a c p -> B (id (gate p)) (Arb.hit st a c).
Proof.
  intros A C [T [G _]]. pose proof (tag a c p A C T) as X.
  destruct (good_tap _ _ H _ _ ltac:(exact Z.lt_0_1) (proj1 C)) as [U V].
  unfold Arb.hit. change (0<=pick st 1 (wen c)<2) in U.
  assert (Y:ev d st (tap_expr 1 (wen c)) = value 1 (Z.b2z (pick st 1 (wen c) =? 1))).
  { rewrite V. assert (pick st 1 (wen c)=0 \/ pick st 1 (wen c)=1) as [->| ->] by lia;reflexivity. }
  exact (logical d st H _ _ _ _ _ G Y X).
Qed.
Lemma expand e b :
  ev d st e = value 1 (Z.b2z b) ->
  ev d st (fill e) = value 32 (if b then 2^32-1 else 0).
Proof.
  intro T. unfold fill,double. pose proof (Pack.evaluate_join d st 1 _ _ _ _ ltac:(lia) T T) as P.
  pose proof (Pack.evaluate_join d st 2 _ _ _ _ ltac:(lia) P P) as Q.
  pose proof (Pack.evaluate_join d st 4 _ _ _ _ ltac:(lia) Q Q) as R.
  pose proof (Pack.evaluate_join d st 8 _ _ _ _ ltac:(lia) R R) as S.
  pose proof (Pack.evaluate_join d st 16 _ _ _ _ ltac:(lia) S S) as V.
  destruct b;exact V.
Qed.
Lemma mask_value a c p : 0<=a<128 -> valid c -> stage a c p ->
  Select.good d st 32 (op (masked p)) (term st a c).
Proof.
  intros A C S. pose proof (gate_value a c p A C S) as G.
  pose proof (expand (op (gate p)) _ G) as M.
  destruct (PhysicalPc.get _ _ H _ _ _ _ (proj2 (proj2 C))) as [V D].
  destruct S as [_ [_ E]]. unfold term. set (x:=word st (id (payload c))) in *.
  assert (P:0<2^32) by lia. set (b:=Arb.hit st a c) in *.
  assert (R:0<=(if b then x else 0)<2^32) by (destruct b;lia).
  split;[exact R|]. apply (compute _ _ H _ _ _ _ _ _ E).
  apply Pack.resize_same;[lia|exact R|].
  change (ev d st (op (payload c)) = value 32 x) in D.
  unfold ev. cbn [evalExpr]. fold (ev d st). rewrite D,M.
  change (Sret (HMapBits (szBAnd (Build_SZ x 32 false)
    (Build_SZ (if b then 2^32-1 else 0) 32 false))) = value 32 (if b then x else 0)).
  destruct b.
  - rewrite (Pack.mask 32 x ltac:(lia) V). reflexivity.
  - unfold szBAnd,szNorm,szNormZ. cbn [zof szof snof]. rewrite !Z.mod_0_l,Z.land_0_r by lia. reflexivity.
Qed.
End Circuit.
End ArbGate.
