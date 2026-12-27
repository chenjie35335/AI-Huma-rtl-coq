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
Module Result.
Record pin := P { id: Z; pg:nat; ix:nat }.
Definition atw p w := located (pg p) (ix p) (id p) w.
Definition refpin p := node (id p).
Definition drives p w x := row_at cells (pg p) (ix p) = Some (assignment (id p) w x).
Definition choose p a b := VExprCond (refpin p) a b.
Definition pad w n e := join w n (RV.lit (w-n) 0) e.
Inductive datum :=
| Normal (t:tap)
| Narrow (n:Z) (t:tap)
| Extend (n:Z) (hi lo:tap)
| Wide (p:pin).
Definition valid v := match v with
| Normal t => proper 32 t
| Narrow n t => 0<n<32 /\ proper n t
| Extend n h t => 0<n<32 /\ proper (32-n) h /\ proper n t
| Wide p => atw p 63
end.
Definition lowExpr v := match v with
| Normal t => tap_expr 32 t
| Narrow n t => pad 32 n (tap_expr n t)
| Extend n h t => join 32 n (tap_expr (32-n) h) (tap_expr n t)
| Wide p => low (id p) 32
end.
Definition wideExpr v := match v with
| Normal t => pad 63 32 (tap_expr 32 t)
| Narrow n t => pad 63 n (tap_expr n t)
| Extend _ _ _ => pad 63 32 (lowExpr v)
| Wide p => refpin p
end.
Definition resultExpr w v := if w =? 32 then lowExpr v else wideExpr v.
Section Evaluation.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation G := (good d st).
Lemma pin_ok p w : 0<w -> atw p w -> G w (refpin p) (word st (id p)).
Proof.
  intros W T. exact (good_tap _ _ H w (Tap (id p) w None (pg p) (ix p)) W (conj T eq_refl)).
Qed.
Lemma zero w : 0 < w -> G w (RV.lit w 0) 0.
Proof. intros W. split;[split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity]. Qed.
Lemma widen w n e x : 0 < n < w -> w <= 63 -> G n e x -> G w (pad w n e) x.
Proof.
  intros N W V.
  pose proof (LoadAddress.combine d st (w-n) n _ _ _ _ ltac:(lia) ltac:(lia) (zero (w-n) ltac:(lia)) V) as Y.
  unfold parts in Y. rewrite Zmod_0_l,Z.shiftl_0_l,Z.lor_0_l,(Z.mod_small _ _ (proj1 V)) in Y
    by (try apply Z.pow_nonzero;lia).
  replace (w-n+n) with w in Y by lia. exact Y.
Qed.
Lemma narrow p : atw p 63 -> G 32 (low (id p) 32) (word st (id p) mod 2^32).
Proof.
  intro T. pose proof (good_tap _ _ H 32 (Tap (id p) 63 (Some 0) (pg p) (ix p)) ltac:(lia)
    ltac:(split;[exact T|cbn;lia])) as B.
  cbn [pick offset key] in B. rewrite Z.add_0_l,bitSlice_alt in B by lia.
  unfold bitSlice' in B. rewrite Z.sub_0_r,Z.pow_0_r,Z.div_1_r in B. exact B.
Qed.
Lemma correct v w : valid v -> w=32 \/ w=63 ->
  exists x, G w (resultExpr w v) x /\ G 32 (lowExpr v) (x mod 2^32).
Proof.
  intro T.
  assert (M : exists x, G 63 (wideExpr v) x /\ G 32 (lowExpr v) (x mod 2^32)).
  { destruct v as [t|n t|n h t|p].
    - pose proof (good_tap _ _ H 32 t ltac:(lia) T) as B.
      exists (pick st 32 t). rewrite (Z.mod_small _ _ (proj1 B)).
      exact (conj (widen 63 32 _ _ ltac:(lia) ltac:(lia) B) B).
    - destruct T as [N T]. pose proof (good_tap _ _ H n t ltac:(lia) T) as B.
      pose proof (widen 32 n _ _ ltac:(lia) ltac:(lia) B) as Y.
      exists (pick st n t). rewrite (Z.mod_small _ _ (proj1 Y)).
      exact (conj (widen 63 n _ _ ltac:(lia) ltac:(lia) B) Y).
    - destruct T as [N [U T]].
      pose proof (LoadAddress.combine d st (32-n) n _ _ _ _ ltac:(lia) ltac:(lia)
        (good_tap _ _ H (32-n) h ltac:(lia) U) (good_tap _ _ H n t ltac:(lia) T)) as Y.
      replace (32-n+n) with 32 in Y by lia.
      exists (parts (pick st (32-n) h) (pick st n t) (32-n) n).
      rewrite (Z.mod_small _ _ (proj1 Y)). exact (conj (widen 63 32 _ _ ltac:(lia) ltac:(lia) Y) Y).
    - exists (word st (id p)). exact (conj (pin_ok _ 63 ltac:(lia) T) (narrow _ T)). }
  destruct M as [x [A B]]. intros [-> | ->].
  - exists (x mod 2^32). rewrite Zmod_mod. exact (conj B B).
  - exists x. exact (conj A B).
Qed.
End Evaluation.
End Result.
