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
Module Bus.
Record tap := Tap { key : Z; size : Z; offset : option Z; page : nat; index : nat }.
Definition tap_expr w t :=
  match offset t with
  | None => node (key t)
  | Some off => VExprPriSelectConstRange (node (key t)) (RV.num (off+w-1)) (RV.num off)
  end.
Definition word (st : State) k := match sfind k st with
  | Sret v => zof (hbits v) | _ => 0 end.
Definition pick st w t :=
  match offset t with
  | None => word st (key t)
  | Some off => bitSlice (word st (key t)) off (off+w)
  end.
Definition proper w t := located (page t) (index t) (key t) (size t) /\
  match offset t with None => size t = w
  | Some o => 0 <= o /\ o+w <= size t /\ size t < 2^32 end.
Definition input_at f p n :=
  match row_at inputs p n with
  | Some (RV.Eqn k _ _ None _) => k = f
  | _ => False end.
Definition routed d st := forall f p n, input_at f p n -> exists u, rd d st f = Sret u.
Record column := Col {
  out_id : Z; width : Z; sources : list tap;
  shifted : Z; mid : Z; fill1 : Z; fill2 : Z;
  p1 : nat; n1 : nat; p2 : nat; n2 : nat; p3 : nat; n3 : nat;
  n4 : nat; n5 : nat
}.
Definition certified c :=
  let w := width c in
  0 < w <= 32 /\ List.length (sources c) = 8%nat /\ Forall (proper w) (sources c) /\
  row_at cells (p1 c) (n1 c) = Some (assignment (shifted c) w
     (shr w (tree_of w (map (tap_expr w) (sources c))))) /\
  row_at cells (p2 c) (n2 c) = Some (assignment (mid c) w
     (VExprCond (node 106618) (node (shifted c)) (node (fill1 c)))) /\
  row_at cells (p3 c) (n3 c) = Some (assignment (out_id c) w
     (VExprCond high (node (mid c)) (node (fill2 c)))) /\
  input_at (fill1 c) 0 (n4 c) /\ input_at (fill2 c) 0 (n5 c).
Definition source st i c := nth i (map (pick st (width c)) (sources c)) 0.
Definition selected st i c := DutTrace.signal st (out_id c) (width c) (source st i c).
Section Sample.
Variables d st : State.
Hypothesis H : observed d st.
Lemma good_tap w t : 0 < w -> proper w t ->
  good d st w (tap_expr w t) (pick st w t).
Proof.
  destruct t as [k b [o|] p n]; cbv [proper tap_expr pick key size page index offset];
    intros W [L T]; destruct (typed _ _ H _ _ _ _ L) as [R [x [B S]]];
    unfold word; rewrite S; unfold good; cbn [bits hbits zof].
  - destruct T as [O [U Bound]]. split.
    + rewrite bitSlice_alt by lia. unfold bitSlice'. replace (o+w-o) with w by lia.
      apply Z.mod_pos_bound. apply Z.pow_pos_nonneg;lia.
    + unfold ev,node. cbn [evalExpr]. unfold rd in R. rewrite R,S.
      change (value (((o+w-1) mod 2^32) - (o mod 2^32)+1)
        (bitSlice (x mod 2^b) (o mod 2^32) ((o+w-1) mod 2^32 + 1)) = value w (bitSlice x o (o+w))).
      rewrite (Z.mod_small x _ B), (Z.mod_small o (2^32) ltac:(lia)),
        (Z.mod_small (o+w-1) (2^32) ltac:(lia)).
      replace (o+w-1-o+1) with w by lia. replace (o+w-1+1) with (o+w) by lia. reflexivity.
  - subst b. split; [exact B|exact (eq_trans R S)].
Qed.
Lemma available_taps w xs : 0 < w -> Forall (proper w) xs ->
  Forall (available d st w) (map (tap_expr w) xs) /\
  map (extract d st w) (map (tap_expr w) xs) = map (pick st w) xs.
Proof.
  intros W T. induction T as [|t xs P _ [A B]]; [split; [constructor|reflexivity]|].
  pose proof (good_tap _ _ W P) as G. cbn [map]. split.
  - constructor; [exists (pick st w t);exact G|exact A].
  - rewrite B. unfold extract at 1. rewrite (proj2 G). cbn [NativeStore.value bits hbits zof].
    now rewrite (Z.mod_small _ _ (proj1 G)).
Qed.
Lemma route i c : (i < 8)%nat -> control d st i -> routed d st -> certified c ->
  selected st i c.
Proof.
  intros I Q F (W & L & A & K & M & B & P & T).
  destruct (available_taps _ _ (proj1 W) A) as [X Y].
  apply (Select.selected d st H (width c) (map (tap_expr (width c)) (sources c))
    i _ _ _ _ _ _ _ _ _ _ _ _ W ltac:(now rewrite length_map) K M B
    (F _ _ _ P) (F _ _ _ T) X I Q).
  rewrite Y. apply nth_error_nth'. now rewrite length_map,L.
Qed.
End Sample.
End Bus.

Fixpoint taps_ok w ts :=
  match ts with
  | [] => True
  | t::xs => Bus.proper w t /\ taps_ok w xs
  end.
Lemma taps_all w ts : taps_ok w ts -> Forall (Bus.proper w) ts.
Proof. induction ts; [constructor|intros [A B]; constructor;auto]. Qed.
Ltac certify_column :=
  unfold Bus.certified; split; [vm_compute;repeat constructor;discriminate|];
  split; [vm_compute;reflexivity|];
  split; [apply taps_all|]; vm_compute; repeat constructor;discriminate.
