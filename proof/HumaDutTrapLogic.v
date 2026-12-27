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
From Huma Require Import HumaDutRobFlags HumaDutPc.
Module TrapLogic.
Definition event i := Tap 89888 12 (Some i) 297 954.
Definition deleg i := Tap 235492 32 (Some i) 848 851.
Definition bit_set st t := pick st 1 t =? 1.
Definition selected st i := bit_set st (event i).
Definition mode st := word st 235493.
Definition causes st :=
  CsrIrq.taken st || (selected st 1 && negb (mode st =? 2)) ||
  selected st 6 || selected st 5 || selected st 4 || selected st 7 || selected st 11.
Section Circuit.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation E := (ev d st).
Lemma band k p n a b x y :
  row_at cells p n = Some (eqn k (VExprBinOp VBinBAnd a b)) ->
  E a = value 1 (Z.b2z x) -> E b = value 1 (Z.b2z y) -> B k (x && y).
Proof.
  intros T X Y. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite X,Y. destruct x,y;reflexivity.
Qed.
Lemma inv k p n a x :
  row_at cells p n = Some (eqn k (VExprUniOp VUniNeg (RV.resize 1 a))) ->
  E a = value 1 (Z.b2z x) -> B k (negb x).
Proof.
  intros T X. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite X. destruct x;reflexivity.
Qed.
Definition any3 a b c := VExprUniOp VUniOr (join 3 2 (node a) (join 2 1 (node b) (node c))).
Lemma twins k p n k' p' n' a b c pa na pb nb pc nc :
  row_at cells p n = Some (eqn k (any3 a b c)) ->
  row_at cells p' n' = Some (eqn k' (any3 a b c)) ->
  located pa na a 1 -> located pb nb b 1 -> located pc nc c 1 ->
  B k' (flag st k).
Proof.
  intros T U A B1 C.
  pose proof (tap_bit _ _ H _ _ _ A) as X. pose proof (tap_bit _ _ H _ _ _ B1) as Y.
  pose proof (tap_bit _ _ H _ _ _ C) as Z.
  assert (P : E (RV.resize 1 (any3 a b c)) = value 1
    (Z.b2z (flag st a || flag st b || flag st c))).
  { unfold ev,any3,node,join,RV.resize,RV.cast. cbn [evalExpr].
    unfold PhysicalGuard.read in X,Y,Z. rewrite X,Y,Z.
    destruct (flag st a),(flag st b),(flag st c);reflexivity. }
  rewrite (ReadRoute.bit_value d st k _ (compute _ _ H _ _ _ _ _ _ T P)).
  exact (compute _ _ H _ _ _ _ _ _ U P).
Qed.
Lemma irq :
  B 57010 (flag st 56995 && CsrIrq.taken st) /\
  B 57021 (flag st 56996 && CsrIrq.taken st).
Proof.
  pose proof (proj1 (CsrIrq.actual _ _ H)) as I.
  pose proof (twins 56995 104 632 57007 104 633 56992 56984 56975 94 727 94 726 94 725
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)) as M.
  pose proof (twins 56996 108 87 57008 108 88 56994 56986 56977 104 631 104 630 104 629
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)) as S.
  split.
  - exact (gate_and d st H 57010 121 362 57007 58447 _ _ ltac:(vm_compute;reflexivity) M I).
  - exact (gate_and d st H 57021 121 363 57008 58447 _ _ ltac:(vm_compute;reflexivity) S I).
Qed.
Lemma modes :
  B 56999 (mode st =? 0) /\ B 57001 (mode st =? 1) /\ B 57003 (mode st =? 3).
Proof.
  destruct (PhysicalPc.get _ _ H 235493 2 848 852 ltac:(vm_compute;auto)) as [D X].
  fold (mode st) in X,D. change (0 <= mode st < 4) in D. unfold rd in X.
  split;[|split].
  - apply (compute _ _ H 56999 1 8 893 (VExprUniOp VUniNot (node 235493)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite X.
    assert (mode st=0 \/ mode st=1 \/ mode st=2 \/ mode st=3) as [-> | [-> | [-> | ->]]] by lia;reflexivity.
  - apply (compute _ _ H 57001 1 8 894 (test (node 235493) (RV.lit 2 1)) _ ltac:(vm_compute;reflexivity)).
    unfold test,ev,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite X.
    assert (mode st=0 \/ mode st=1 \/ mode st=2 \/ mode st=3) as [-> | [-> | [-> | ->]]] by lia;reflexivity.
  - apply (compute _ _ H 57003 1 8 895 (test (node 235493) (RV.lit 2 3)) _ ltac:(vm_compute;reflexivity)).
    unfold test,ev,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite X.
    assert (mode st=0 \/ mode st=1 \/ mode st=2 \/ mode st=3) as [-> | [-> | [-> | ->]]] by lia;reflexivity.
Qed.
End Circuit.
End TrapLogic.
