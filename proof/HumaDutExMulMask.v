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
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExMul HumaDutArbGate HumaDutStatusBits.
Module ExMulMask.
Inductive packet :=
 | Pin (w:Z) (t:tap)
 | Lit (w x:Z)
 | Cat (a b:packet).
Definition pin k p n w := Pin w (Tap k w None p n).
Definition sub k p n w i m := Pin m (Tap k w (Some i) p n).
Fixpoint width t :=
  match t with Pin w _ | Lit w _ => w | Cat a b => width a + width b end.
Fixpoint expr t :=
  match t with
  | Pin w p => tap_expr w p | Lit w x => RV.lit w x
  | Cat a b => join (width a + width b) (width b) (expr a) (expr b)
  end.
Fixpoint data st t :=
  match t with
  | Pin w p => pick st w p | Lit w x => x
  | Cat a b => parts (data st a) (data st b) (width a) (width b)
  end.
Fixpoint valid t :=
  match t with
  | Pin w p => 0<w /\ proper w p
  | Lit w x => 0<=x<2^w
  | Cat a b => 0<width a /\ 0<width b<2^32 /\ valid a /\ valid b
  end.
Definition mask193 e := let m:=double 32 (fill e) in join 193 128 (join 65 64 e m) (double 64 m).
Definition mask79 e :=
  let two:=double 1 e in let four:=double 2 two in
  join 79 64 (join 15 8 (join 7 4 (join 3 2 e two) four) (double 4 four))
    (double 32 (fill e)).
Definition gate k i := VExprPriSelectConstRange (node k) (RV.num i) (RV.num i).
Definition stage w f l t (m:RV.expr) := width t = w /\ valid t /\
  drives l w (VExprBinOp VBinBAnd (expr t) (f m)).
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (Select.good d st).
Local Notation E := (ev d st).
Lemma payload t : valid t -> G (width t) (expr t) (data st t).
Proof.
  induction t; cbn [valid width expr data].
  - intros [W T]. exact (good_tap d st H _ _ W T).
  - intro X. split;[exact X|reflexivity].
  - intros [W [N [A B]]]. split;[apply StatusBits.bound;lia|].
    apply join_value;auto. exact (proj2 (IHt1 A)). exact (proj2 (IHt2 B)).
Qed.
Definition expand w f := forall e b, E e = value 1 (Z.b2z b) ->
  E (f e) = value w (if b then 2^w-1 else 0).
Lemma expand193 : expand 193 mask193.
Proof.
  intros e b T. pose proof (ArbGate.expand d st e b T) as V.
  pose proof (Pack.evaluate_join d st 32 _ _ _ _ ltac:(lia) V V) as P.
  pose proof (Pack.evaluate_join d st 64 _ _ _ _ ltac:(lia) P P) as Q.
  pose proof (join_value d st 1 64 _ _ _ _ ltac:(lia) ltac:(lia) T P) as R.
  pose proof (join_value d st 65 128 _ _ _ _ ltac:(lia) ltac:(lia) R Q) as S.
  destruct b;exact S.
Qed.
Lemma expand79 : expand 79 mask79.
Proof.
  intros e b T. pose proof (ArbGate.expand d st e b T) as V.
  pose proof (Pack.evaluate_join d st 32 _ _ _ _ ltac:(lia) V V) as P.
  pose proof (Pack.evaluate_join d st 1 _ _ _ _ ltac:(lia) T T) as Q.
  pose proof (Pack.evaluate_join d st 2 _ _ _ _ ltac:(lia) Q Q) as R.
  pose proof (Pack.evaluate_join d st 4 _ _ _ _ ltac:(lia) R R) as S.
  pose proof (join_value d st 1 2 _ _ _ _ ltac:(lia) ltac:(lia) T Q) as U.
  pose proof (join_value d st 3 4 _ _ _ _ ltac:(lia) ltac:(lia) U R) as W.
  pose proof (join_value d st 7 8 _ _ _ _ ltac:(lia) ltac:(lia) W S) as X.
  pose proof (join_value d st 15 64 _ _ _ _ ltac:(lia) ltac:(lia) X P) as Y.
  destruct b;exact Y.
Qed.
Lemma masked w f l t m b : 0<w -> expand w f -> stage w f l t m ->
  E m = value 1 (Z.b2z b) ->
  G w (op l) (if b then data st t else 0).
Proof.
  intros W F [A [T L]] M. pose proof (F _ _ M) as Y.
  pose proof (payload _ T) as U. rewrite A in U. destruct U as [B X].
  assert (R:0<=(if b then data st t else 0)<2^w) by (destruct b;lia).
  split;[exact R|]. apply (Frame.compute _ _ H _ _ _ _ _ _ L).
  apply Pack.resize_same;[exact W|exact R|].
  unfold ev. cbn [evalExpr]. fold (ev d st). rewrite X,Y.
  change (Sret (HMapBits (szBAnd (Build_SZ (data st t) w false)
    (Build_SZ (if b then 2^w-1 else 0) w false))) = value w (if b then data st t else 0)).
  destruct b.
  - rewrite (Pack.mask w _ W B). reflexivity.
  - unfold szBAnd,szNorm,szNormZ. cbn [zof szof snof].
    rewrite Z.max_id,!Z.mod_0_l,Z.land_0_r by (apply Z.pow_nonzero;lia). reflexivity.
Qed.
Lemma merge w l a b x : 0<w -> drives l w (VExprBinOp VBinBOr (op a) (op b)) ->
  G w (op a) x -> G w (op b) 0 -> G w (op l) x.
Proof.
  intros W T [X P] [_ Q]. split;[exact X|].
  apply (Frame.compute _ _ H _ _ _ _ _ _ T). apply Pack.resize_same;[exact W|exact X|].
  unfold ev. cbn [evalExpr]. fold (ev d st). rewrite P,Q.
  change (Sret (HMapBits (szBOr (Build_SZ x w false) (Build_SZ 0 w false))) = value w x).
  unfold szBOr,szNorm,szNormZ. cbn [zof szof snof].
  rewrite Z.max_id,!Z.mod_0_l,Z.lor_0_r,!Z.mod_mod,(Z.mod_small _ _ X)
    by (apply Z.pow_nonzero;lia). reflexivity.
Qed.
End Run.
End ExMulMask.
