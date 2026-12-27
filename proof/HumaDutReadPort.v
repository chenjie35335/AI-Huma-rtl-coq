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
From Huma Require Import HumaDutReadBank.
Module ReadPort.
Import ReadBank Bus Select.
Record port := Port {
  idx : Z; cmp : Z; raw : Z; mid : Z; data : Z; u : Z; v : Z;
  pi : nat; ni : nat; pc : nat; nc : nat; ps : nat; ns : nat;
  pm : nat; nm : nat; pd : nat; nd : nat; pu : nat; nu : nat; pv : nat; nv : nat }.
Definition cert b inst off c :=
  row_at cells (pi c) (ni c) = Some (assignment (idx c) 6 (index_expr inst off)) /\
  row_at cells (pc c) (nc c) = Some (assignment (cmp c) 1 (legal_index (idx c))) /\
  row_at cells (ps c) (ns c) = Some (assignment (raw c) 32 (shift_expr b (idx c))) /\
  row_at cells (pm c) (nm c) = Some (assignment (mid c) 32
      (VExprCond (node (cmp c)) (node (raw c)) (node (u c)))) /\
  row_at cells (pd c) (nd c) = Some (assignment (data c) 32
      (VExprCond (upper_bit (idx c)) (node (mid c)) (node (v c)))) /\
  input_at (u c) (pu c) (nu c) /\ input_at (v c) (pv c) (nv c).
Definition field inst off :=
  VExprPriSelectConstRange (node inst) (RV.num (off+5-1)) (RV.num off).
Section Frame.
Variables d st : State.
Hypothesis H : observed d st.
Lemma idx_eval inst off a :
  ev d st (field inst off) = value 5 a -> 0 <= a < 32 ->
  ev d st (RV.resize 6 (index_expr inst off)) = value 6 (63-a).
Proof.
  intros R A. apply Pack.resize_same; [lia|lia|].
  change (ev d st (VExprUniOp VUniNeg (RV.resize 6 (join 6 5 (RV.lit 1 0) (field inst off)))) = value 6 (63-a)).
  unfold ev,join,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in R. rewrite R.
  assert (K : a = Z.of_nat (Z.to_nat a)) by lia.
  assert (N : (Z.to_nat a < 32)%nat) by lia.
  rewrite K. remember (Z.to_nat a) as i. do 32 (destruct i; [reflexivity|]). lia.
Qed.

Lemma controls k a : 0 <= a < 32 -> rd d st k = value 6 (63-a) ->
  ev d st (low k 5) = value 5 (31-a) /\
  ev d st (upper_bit k) = value 1 1 /\
  ev d st (RV.resize 1 (legal_index k)) = value 1 1.
Proof.
  intros A R. unfold ev,low,node,upper_bit,legal_index,sign,RV.resize,RV.cast.
  unfold node. cbn [evalExpr]. unfold rd in R. rewrite R.
  assert (K : a = Z.of_nat (Z.to_nat a)) by lia.
  assert (N : (Z.to_nat a < 32)%nat) by lia.
  rewrite K. remember (Z.to_nat a) as i. do 32 (destruct i; [repeat split|]). lia.
Qed.

Lemma access b inst p n off c :
  routed d st -> ready b -> cert b inst off c ->
  proper 5 (Tap inst 32 (Some off) p n) ->
  let i := Z.to_nat (bitSlice (word st inst) off (off + 5)) in
  word st (data c) = nth i (words st b) 0.
Proof.
  intros U B (I&C&X&M&Y&T&F) P i.
  destruct (good_tap _ _ H 5 _ ltac:(lia) P) as [A R].
  change (0 <= bitSlice (word st inst) off (off+5) < 32) in A.
  change (ev d st (field inst off) = value 5 (bitSlice (word st inst) off (off+5))) in R.
  pose proof (compute _ _ H _ _ _ _ _ _ I (idx_eval _ _ _ R A)) as J.
  destruct (controls _ _ A J) as [Q [G L]].
  pose proof (compute _ _ H _ _ _ _ _ _ C L) as K.
  destruct (packed_full _ _ H b B) as [_ [Len [z [_ Rs]]]].
  assert (E : nth_error (words st b) i = Some (nth i (words st b) 0)).
  { apply nth_error_nth'. unfold i. lia. }
  pose proof (proj1 (Rs _ _ E)) as V.
  pose proof (shift_bank _ _ H _ _ _ _ B A Q E) as S.
  pose proof (compute _ _ H _ _ _ _ _ _ X S) as Raw.
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ M ltac:(lia) V K Raw (U _ _ _ T)) as Mid.
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ Y ltac:(lia) V G Mid (U _ _ _ F)) as Result.
  rewrite (read_eq d st (data c) (proj1 (lookup _ _ H _ _ _ Y))) in Result.
  unfold word at 1. rewrite Result. reflexivity.
Qed.
End Frame.
End ReadPort.
