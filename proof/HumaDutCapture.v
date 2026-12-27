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

From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus HumaDutInput.
Import Frame NativeStore Bus.
From Huma Require Import HumaDutEdge HumaDutSlots.
Module Capture.
Definition shifted w (t:tap) := match offset t with Some _ => (w =? 6) && (size t =? 4) | _ => false end.
Definition len w t := if shifted w t then 3 else w.
Definition rhs w t := if shifted w t then join 6 3 (tap_expr 3 t) (RV.lit 3 0) else tap_expr w t.
Definition sample st w t := if shifted w t then pick st 3 t * 8 else pick st w t.
Definition ff w (a t:tap) :=
  offset a = None /\ 0 < w /\ proper (len w t) t /\
  row_at cells (page a) (index a) = Some (RV.Eqn (key a) w true None (RV.resize w (rhs w t))).
Fixpoint pairs w xs ys :=
  match xs, ys with
  | [], [] => True
  | x::xs, y::ys => ff w x y /\ pairs w xs ys
  | _,_ => False end.
Definition checked c ts := pairs (width c) (sources c) ts.
Definition prior st i c ts := nth i (map (sample st (width c)) ts) 0.
Section Run.
Variables d st next : State.
Hypothesis H : observed d st.
Hypothesis U : DutEdge.updates d st next.
Lemma shifted_tap t : proper 3 t ->
  Select.good d st 6 (join 6 3 (tap_expr 3 t) (RV.lit 3 0)) (pick st 3 t * 8).
Proof.
  intro T. destruct (good_tap _ _ H 3 t ltac:(lia) T) as [B E].
  change (0 <= pick st 3 t < 8) in B.
  split; [change (0 <= pick st 3 t * 8 < 64);lia|].
  pose proof (Pack.evaluate_join d st 3 _ (RV.lit 3 0) _ 0 ltac:(lia) E eq_refl) as A.
  unfold Pack.both in A. replace (0 mod 2^3) with 0 in A by reflexivity. rewrite Z.lor_0_r in A.
  change (0 <= pick st 3 t < 2^3) in B.
  rewrite (Z.mod_small _ _ B), Z.shiftl_mul_pow2 in A by lia. exact A.
Qed.
Lemma capture w a t : ff w a t -> pick next w a = sample st w t.
Proof.
  intros [O [W [P R]]].
  assert (G : Select.good d st w (rhs w t) (sample st w t)).
  { unfold rhs,sample,len in *. destruct (shifted w t) eqn:E; [|now apply good_tap].
    unfold shifted in E. destruct (offset t); [|discriminate].
    apply andb_true_iff in E as [E _]. apply Z.eqb_eq in E. subst w. now apply shifted_tap. }
  unfold pick,word. rewrite O.
  pose proof (Pack.resize_same d st _ _ _ W (proj1 G) (proj2 G)) as A.
  pose proof (U _ _ _ R eq_refl eq_refl _ A) as Y. cbn [RV.lhs] in Y. now rewrite Y.
Qed.
Lemma group w xs ys : pairs w xs ys ->
  map (pick next w) xs = map (sample st w) ys.
Proof.
  revert ys. induction xs; intros [|t ys] P; try contradiction; [reflexivity|].
  destruct P as [P Q]. cbn [map]. now rewrite (capture _ _ _ P),(IHxs _ Q).
Qed.
End Run.
Theorem previous start env snapshots j c ts i :
  DutTrace.legal start env snapshots (S j) -> checked c ts ->
  source (fst (snapshots (S j))) i c = prior (fst (snapshots j)) i c ts.
Proof.
  intros L C. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  unfold source,prior. now rewrite (group _ _ _ H U _ _ _ C).
Qed.
End Capture.
Ltac certify_ff := vm_compute;repeat constructor;discriminate.
