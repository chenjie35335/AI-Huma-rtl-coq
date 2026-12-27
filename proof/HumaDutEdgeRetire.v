From Coq Require Import List ZArith Bool Lia PrimString Permutation.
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
From Huma Require Import HumaDutInputPass HumaDutInputState HumaDutInput HumaDutFrame.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutEdge HumaDutStore HumaDutPack HumaDutBus HumaDutSlots HumaDutRetire.
Import Frame NativeStore Bus.
Module EdgeRetire.

Definition register k w x := RV.Eqn k w true None (RV.resize w (node x)).
Lemma capture d st next k w x p n q r :
  observed d st -> DutEdge.updates d st next ->
  row_at cells p n = Some (register k w x) -> located q r x w -> 0 < w ->
  sfind k next = sfind x st.
Proof.
  intros H U E T W. destruct (typed _ _ H _ _ _ _ T) as [R [v [B V]]].
  rewrite V. refine (U _ _ _ E eq_refl eq_refl _ _).
  apply (Pack.resize_same d st w (node x) v W B). exact (eq_trans R V).
Qed.
Theorem retired_capture start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  sfind 232806 (fst (snapshots (S j))) = sfind 173650 (fst (snapshots j)).
Proof.
  intro L. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  exact (capture _ _ _ 232806 8 173650 846 840 298 1056 H U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)).
Qed.
Theorem store_capture start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  sfind 232197 (fst (snapshots (S j))) = sfind 174742 (fst (snapshots j)).
Proof.
  intro L. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  exact (capture _ _ _ 232197 1 174742 846 231 322 753 H U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)).
Qed.

Definition twice w x := join (2*w) w x x.
Definition reset_mask := twice 4 (twice 2 (twice 1 (node 2))).
Lemma mask_row : row_at cells 298 1056 = Some (assignment 173650 8
  (VExprBinOp VBinBAnd (node 58583) reset_mask)).
Proof. vm_compute;reflexivity. Qed.

Lemma mask d st b :
  rd d st 2 = value 1 (Z.b2z b) -> ev d st reset_mask = value 8 (if b then 255 else 0).
Proof.
  intro B. unfold ev,reset_mask,twice,join,RV.cast,node. cbn [evalExpr].
  unfold rd in B. rewrite B. destruct b;reflexivity.
Qed.
Lemma masked_value d st b x :
  observed d st -> rd d st 2 = value 1 (Z.b2z b) ->
  0 <= x < 2^8 -> rd d st 58583 = value 8 x ->
  rd d st 173650 = value 8 (if b then x else 0).
Proof.
  intros H B X V.
  apply (compute _ _ H _ _ _ _ _ _ mask_row).
  apply Pack.resize_same; [lia|destruct b;lia|].
  pose proof (mask _ _ _ B) as M.
  unfold ev in M |- *. cbn [evalExpr]. unfold node. cbn [evalExpr]. unfold rd in V. rewrite V,M.
  destruct b.
  - change (value 8 (Z.land ((x mod 2^8) mod 2^8) (Z.ones 8)) = value 8 x).
    rewrite Z.land_ones by lia. now rewrite !Zmod_mod, (Z.mod_small _ _ X).
  - change (value 8 (Z.land ((x mod 2^8) mod 2^8) 0) = value 8 0).
    now rewrite Z.land_0_r.
Qed.

Theorem retired_source start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  exists b, DutTrace.signal (env j) reset_n_id 1 (Z.b2z b) /\
    word (fst (snapshots (S j))) 232806 =
      if b then word (fst (snapshots j)) 58583 else 0.
Proof.
  intro L.
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [A D]]].
  destruct (D _ _ _ Retire.reset_row) as [z [B Z]].
  change (0 <= z < 2) in B. change (sfind 2 (env j) = value 1 z) in Z.
  assert (T : exists b, z=Z.b2z b).
  { assert (z=0 \/ z=1) as [-> | ->] by lia; [exists false|exists true];reflexivity. }
  destruct T as [b ->]. exists b. split; [exact (conj B Z)|].
  destruct (typed _ _ H 296 549 58583 8 ltac:(vm_compute;auto)) as [R [x [X V]]].
  pose proof (masked_value _ _ b x H (eq_trans (A _ _ _ Retire.reset_row) Z) X (eq_trans R V)) as N.
  rewrite (proj1 (typed _ _ H 298 1056 173650 8 ltac:(vm_compute;auto))) in N.
  unfold word. rewrite (retired_capture _ _ _ _ L), N, V. reflexivity.
Qed.

Definition rob_valid st i := bitSlice (word st 58583) (Z.of_nat i) (Z.of_nat i+1).
Theorem active_iff start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  (PhysicalGuard.active (fst (snapshots (S j))) <->
   DutTrace.signal (env (S j)) reset_n_id 1 1 /\
   DutTrace.signal (env j) reset_n_id 1 1 /\
   rob_valid (fst (snapshots j)) (Slots.slot (env (S j))) = 1).
Proof.
  intro L. rewrite (Retire.enable_iff _ _ _ _ L).
  destruct (retired_source _ _ _ _ L) as [b [Reset F]].
  unfold Retire.enabled,Retire.retired,rob_valid. rewrite F.
  destruct b.
  - change (DutTrace.signal (env j) reset_n_id 1 1) in Reset. tauto.
  - split.
    + intros [_ Bad]. unfold bitSlice in Bad. rewrite Z.shiftr_0_l,Z.land_0_l in Bad. discriminate.
    + intros [_ [Bad _]]. pose proof (Retire.unique _ _ _ _ _ Reset Bad). discriminate.
Qed.
End EdgeRetire.
Print Assumptions EdgeRetire.active_iff.
