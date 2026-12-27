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
Module FetchLine.
Definition ftq i := Tap (nth i [177210;177228;177244;177262;177280;177298;177317;177333] 0)
  447 (Some 130) 250 (249+17*i).
Definition off i := Tap (Dest.row i) 147 (Some 76) 217 (42+i).
Definition tap_id i := nth i [177214;177231;177247;177265;177283;177301;177320;177336] 0.
Definition extract line idx := VExprBinOp VBinShr line (VExprBinOp VBinMul idx (RV.num 32)).
Definition cert i :=
  proper 256 (ftq i) /\ proper 3 (off i) /\
  row_at cells 251 (110+29*i) = Some (assignment (tap_id i) 32
    (extract (tap_expr 256 (ftq i)) (tap_expr 3 (off i)))) /\
  row_at cells 846 (201+35*i) =
    Some (EdgeRetire.register (232167+35*Z.of_nat i) 32 (tap_id i)).
Definition instruction st i := let line := pick st 256 (ftq i) in
  let idx := pick st 3 (off i) in Z.shiftr line (idx * 32) mod 2^32.
Lemma shift d st line idx z i :
  good d st 256 line z -> good d st 3 idx i ->
  ev d st (RV.resize 32 (extract line idx)) = value 32 (Z.shiftr z (i*32) mod 2^32).
Proof.
  intros [B A] [I E]. unfold ev,RV.resize,RV.cast,extract in *. cbn [evalExpr sfbits]. rewrite A,E.
  change (Sret (HMapBits (szBAnd
    (szCastV (Build_SZ 32 32 false)
      (Build_SZ (Z.shiftr (z mod 2^256) (((i mod 2^3)*32) mod 2^32)) (8*32) false))
    (Build_SZ (2^32-1) 32 false))) = value 32 (Z.shiftr z (i*32) mod 2^32)).
  rewrite (Z.mod_small _ _ B), (Z.mod_small _ _ I), (Z.mod_small (i*32) (2^32) ltac:(lia)),
    trunc by lia. rewrite mask by (try lia;apply Z.mod_pos_bound;lia). reflexivity.
Qed.
Theorem previous start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i < 8)%nat ->
  LoadFetch.raw (fst (snapshots (S j))) i = instruction (fst (snapshots j)) i.
Proof.
  intros L I. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  assert (C : cert i) by (do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia).
  destruct C as [F [O [A R]]].
  assert (T : located 251 (110+29*i) (tap_id i) 32) by (unfold located;rewrite A;split;reflexivity).
  pose proof (compute _ _ H _ _ _ _ _ _ A
    (shift d _ _ _ _ _ (good_tap d _ H 256 _ ltac:(lia) F) (good_tap d _ H 3 _ ltac:(lia) O))) as X.
  rewrite (proj1 (typed _ _ H _ _ _ _ T)) in X.
  unfold LoadFetch.raw,word. rewrite (EdgeRetire.capture _ _ _ _ _ _ _ _ _ _ H U R T ltac:(lia)), X.
  reflexivity.
Qed.
End FetchLine.
Print Assumptions FetchLine.previous.
