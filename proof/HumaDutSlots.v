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
Module Slots.
Definition slot (env : State) := Z.to_nat (word env 20).
Lemma selector_row : row_at inputs 0 19 =
    Some (RV.Eqn 20 3 false None (RV.resize 3 (RV.lit 1 0))).
Proof. vm_compute. reflexivity. Qed.
Theorem on_trace start env snapshots k :
  DutTrace.legal start env snapshots k ->
  let i := slot (env k) in
  (i < 8)%nat /\ forall c, certified c -> selected (fst (snapshots k)) i c.
Proof.
  intros L i. destruct (DutInput.at_edge _ _ _ _ L) as [d [F [A B]]].
  destruct (B _ _ _ selector_row) as [z [Z T]].
  change (sfind 20 (env k) = value 3 z) in T. change (0 <= z < 8) in Z.
  assert (I : i = Z.to_nat z) by (unfold i,slot,word;rewrite T;reflexivity).
  assert (N : (i < 8)%nat) by lia. split; [exact N|].
  pose proof (A _ _ _ selector_row) as X.
  change (rd d (fst (snapshots k)) 20 = sfind 20 (env k)) in X.
  assert (S : rd d (fst (snapshots k)) 20 = value 3 (Z.of_nat i)).
  { rewrite I, Z2Nat.id by lia. exact (eq_trans X T). }
  intros c C. refine (route _ _ F _ _ N (Select.selector _ _ F _ N S) _ C).
  intros f p n U. unfold input_at in U.
  destruct (row_at inputs p n) as [[j w b a e]|] eqn:E; [|contradiction].
  destruct a; [contradiction|]. change (j=f) in U. subst f.
  destruct (B _ _ _ E) as [v [_ V]]. eexists. exact (eq_trans (A _ _ _ E) V).
Qed.
End Slots.
