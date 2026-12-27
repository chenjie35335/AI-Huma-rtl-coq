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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
Module StqRead.
Local Opaque array.
Record channel := Channel { rob : pin; inv : pin; signed_ok : pin; shifted : pin;
  missing : pin; middle : pin; unknown : pin }.
Definition idx r := Tap (id (rob r)) 147 (Some 20) (pg (rob r)) (ix (rob r)).
Definition index st r := pick st 6 (idx r).
Definition complement r :=
  VExprUniOp VUniNeg (RV.resize 7 (join 7 6 (RV.lit 1 0) (tap_expr 6 (idx r)))).
Definition guard r := VExprBinOp VBinGe (sign (ref (inv r))) (sign (RV.lit 7 64)).
Definition high r := VExprPriSelectConstRange (ref (inv r)) (RV.num 6) (RV.num 6).
Definition routed_input x := input_at (id x) (pg x) (ix x).
Definition cert r t :=
  proper 6 (idx r) /\ drives (inv r) 7 (complement r) /\
  drives (signed_ok r) 1 (guard r) /\
  drives (shifted r) 166 (port (id (inv r))) /\
  routed_input (missing r) /\ routed_input (unknown r) /\
  drives (middle r) 166 (VExprCond (ref (signed_ok r)) (ref (shifted r)) (ref (missing r))) /\
  drives (entry t) 166 (VExprCond (high r) (ref (middle r)) (ref (unknown r))).
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Hypothesis U : routed d st.
Local Notation E := (ev d st).
Local Notation R := (rd d st).
Lemma decode r :
  proper 6 (idx r) -> drives (inv r) 7 (complement r) -> drives (signed_ok r) 1 (guard r) ->
  let q := index st r in
  0 <= q < 64 /\ E (low (id (inv r)) 6) = value 6 (63-q) /\
  E (high r) = value 1 1 /\ R (id (signed_ok r)) = value 1 1.
Proof.
  intros P A B q. destruct (good_tap _ _ H 6 (idx r) ltac:(lia) P) as [N S].
  fold (index st r) in N,S. fold q in N,S. change (0 <= q < 64) in N.
  split;[exact N|].
  assert (Q : exists i:nat, (i < 64)%nat /\ q = Z.of_nat i).
  { exists (Z.to_nat q). lia. }
  destruct Q as [i [I J]].
  assert (X : R (id (inv r)) = value 7 (127-q)).
  { apply (compute _ _ H _ _ _ _ _ _ A).
    unfold ev,complement,join,RV.resize,RV.cast in *. cbn [evalExpr sfbits].
    rewrite S,J. do 64 (destruct i;[reflexivity|]). lia. }
  unfold rd in X. split;[|split].
  - unfold ev,low,node. cbn [evalExpr]. rewrite X,J.
    do 64 (destruct i;[reflexivity|]). lia.
  - unfold ev,high,ref,node. cbn [evalExpr]. rewrite X,J.
    do 64 (destruct i;[reflexivity|]). lia.
  - apply (compute _ _ H _ _ _ _ _ _ B).
    unfold ev,guard,sign,ref,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
    rewrite X,J. do 64 (destruct i;[reflexivity|]). lia.
Qed.
Lemma array_shift k q :
  0 <= q < 64 -> E (low k 6) = value 6 (63-q) ->
  E (RV.resize 166 (port k)) = value 166 (item st q).
Proof.
  intros Q L. pose proof (evaluate _ _ _ H registers) as A. rewrite total in A.
  unfold ev,RV.resize,RV.cast,port in *. cbn [evalExpr sfbits]. rewrite A,L.
  change (Sret (HMapBits (szBAnd
    (Build_SZ (Z.shiftr (pack st array mod 2^10624)
      ((((63-q) mod 2^6)*166) mod 2^32) mod 2^166) 166 false)
    (Build_SZ (2^166-1) 166 false))) = value 166 (item st q)).
  rewrite (Z.mod_small (63-q) (2^6) ltac:(lia)),(Z.mod_small ((63-q)*166) (2^32) ltac:(lia)).
  rewrite Pack.mask by (try lia;apply Z.mod_pos_bound;lia). reflexivity.
Qed.
Lemma read r t : cert r t ->
  0 <= index st r < 64 /\ word st (id (entry t)) = item st (index st r).
Proof.
  intros [P [A [B [C [I [J [D F]]]]]]].
  destruct (decode _ P A B) as [Q [L [X Y]]]. split;[exact Q|].
  assert (W : 0 <= item st (index st r) < 2^166) by (apply Z.mod_pos_bound;lia).
  pose proof (compute _ _ H _ _ _ _ _ _ C (array_shift _ _ Q L)) as V.
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ D ltac:(lia) W Y V (U _ _ _ I)) as R1.
  exact (result _ _ H _ _ _ _ F
    (mux_value _ _ H _ _ _ _ _ _ _ _ F ltac:(lia) W X R1 (U _ _ _ J))).
Qed.
End Run.
End StqRead.
