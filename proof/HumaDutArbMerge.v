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
From Huma Require Import HumaDutArbGate.
Module ArbMerge.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (Select.good d st 32).
Lemma bound x y : 0<=x<2^32 -> 0<=y<2^32 -> 0<=Z.lor x y<2^32.
Proof.
  intros X Y. assert (E:Z.lor x y mod 2^32 = Z.lor x y).
  { rewrite <- Z.land_ones,Z.land_lor_distr_l,!Z.land_ones,(Z.mod_small _ _ X),(Z.mod_small _ _ Y) by lia.
    reflexivity. }
  rewrite <- E. apply Z.mod_pos_bound;lia.
Qed.
Lemma pair k e f x y : drives k 32 (VExprBinOp VBinBOr e f) ->
  G e x -> G f y -> G (op k) (Z.lor y x).
Proof.
  intros T [X P] [Y Q]. rewrite Z.lor_comm. pose proof (bound _ _ X Y) as U.
  split;[exact U|]. apply (compute _ _ H _ _ _ _ _ _ T). apply Pack.resize_same;[lia|exact U|].
  unfold ev. cbn [evalExpr]. fold (ev d st). rewrite P,Q.
  change (value 32 (Z.lor ((x mod 2^32) mod 2^32) ((y mod 2^32) mod 2^32)) = value 32 (Z.lor x y)).
  rewrite !Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y) by lia. reflexivity.
Qed.
Lemma reduce a cs ps : 0<=a<128 -> Forall valid cs -> chain a cs ps ->
  ps<>[] -> G (op (Arb.head ps)) (merge st a cs).
Proof.
  intros A V. revert ps. induction V as [|c cs C V IH];intros [|p ps] K P;try contradiction.
  destruct K as [T [U K]]. pose proof (ArbGate.mask_value _ _ H a c p A C T) as M.
  change (G (op (total p)) (Z.lor (term st a c) (merge st a cs))).
  destruct ps as [|q ps].
  - destruct cs;[|contradiction]. change (total p = masked p) in U. rewrite U.
    change (G (op (masked p)) (Z.lor (term st a c) 0)). now rewrite Z.lor_0_r.
  - exact (pair _ _ _ _ _ U (IH _ K ltac:(discriminate)) M).
Qed.
Lemma data_value a r ps :
  0<=a<128 -> PrfEdge.certified r -> wiring a r ps ->
  word st (id (data r)) = merge st a ports.
Proof.
  intros A (_ & _ & _ & _ & _ & _ & D) [_ [T U]].
  assert (N:ps<>[]) by (intros ->;contradiction).
  pose proof (proj2 (reduce _ _ _ A checked U N)) as V. rewrite <- T in V.
  change (rd d st (id (data r)) = value 32 (merge st a ports)) in V.
  rewrite (proj1 (typed _ _ H _ _ _ _ D)) in V. unfold word. rewrite V. reflexivity.
Qed.
End Circuit.
End ArbMerge.
