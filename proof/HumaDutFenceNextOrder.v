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
From Huma Require Import HumaDutTrapLogic.
From Huma Require Import HumaDutTrapLogic HumaDutTrapPriority HumaDutCapture
  HumaDutFenceBank HumaDutFence HumaDutEdge HumaDutPriority.
From Huma Require Import HumaDutFenceNextControl HumaDutWbBase HumaDutInput.
Module FenceOrder.
Import RobFlags FenceControl.
Definition dup n x := join (2*n) n x x.
Definition wide k := dup 8 (dup 4 (dup 2 (dup 1 (node k)))).
Definition regs := [232164;232199;232234;232269;232304;232339;232374;232409].
Definition words := map wide regs.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma good_word k n : located 846 n k 1 ->
  good d st 16 (wide k) (if flag st k then 65535 else 0).
Proof.
  intro E. pose proof (tap_bit _ _ H _ _ _ E) as P.
  pose proof (evaluate_join d st 1 (node k) (node k) (Z.b2z (flag st k)) (Z.b2z (flag st k)) ltac:(lia) P P) as X1.
  pose proof (evaluate_join d st 2 _ _ _ _ ltac:(lia) X1 X1) as X2.
  pose proof (evaluate_join d st 4 _ _ _ _ ltac:(lia) X2 X2) as X4.
  pose proof (evaluate_join d st 8 _ _ _ _ ltac:(lia) X4 X4) as X8.
  destruct (flag st k);split;[lia|exact X8|lia|exact X8].
Qed.
Lemma all : Forall (available d st 16) words.
Proof.
  constructor;[exists (if flag st 232164 then 65535 else 0); exact (good_word 232164 198 ltac:(vm_compute;auto))|].
  constructor;[exists (if flag st 232199 then 65535 else 0); exact (good_word 232199 233 ltac:(vm_compute;auto))|].
  constructor;[exists (if flag st 232234 then 65535 else 0); exact (good_word 232234 268 ltac:(vm_compute;auto))|].
  constructor;[exists (if flag st 232269 then 65535 else 0); exact (good_word 232269 303 ltac:(vm_compute;auto))|].
  constructor;[exists (if flag st 232304 then 65535 else 0); exact (good_word 232304 338 ltac:(vm_compute;auto))|].
  constructor;[exists (if flag st 232339 then 65535 else 0); exact (good_word 232339 373 ltac:(vm_compute;auto))|].
  constructor;[exists (if flag st 232374 then 65535 else 0); exact (good_word 232374 408 ltac:(vm_compute;auto))|].
  constructor;[exists (if flag st 232409 then 65535 else 0); exact (good_word 232409 443 ltac:(vm_compute;auto))|].
  constructor.
Qed.
Lemma head_selected : Select.control d st 0 -> routed d st ->
    flag st 232164 = true -> word st 104064 = 65535.
Proof.
  intros S A B.
  pose proof (good_word 232164 198 ltac:(vm_compute;auto)) as [_ V]. rewrite B in V.
  assert (O : DutTrace.signal st 104064 16 65535).
  { apply (Select.selected d st H 16 words 0 104051 104055 104064 362504 362505
              57 42 95 563 105 96 65535 ltac:(lia) eq_refl
              ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
              ltac:(vm_compute;reflexivity)
              (A _ 0%nat 200%nat ltac:(vm_compute;reflexivity))
              (A _ 0%nat 201%nat ltac:(vm_compute;reflexivity)) all ltac:(lia) S).
    change (Some (extract d st 16 (wide 232164)) = Some 65535).
    unfold extract. rewrite V. reflexivity. }
  unfold word. rewrite (proj2 O). reflexivity.
Qed.

Lemma head_data : kind st 0 = 8 -> normal st -> PhysicalGuard.read d st 200468 true.
Proof.
  intros K N.
  pose proof (drained _ _ H (or_introl K) N) as W.
  pose proof (inv _ _ H 206082 57 80 158364 _ ltac:(vm_compute;reflexivity) W) as P.
  pose proof (tap_bit d st H 89897 288 72 ltac:(vm_compute;auto)) as E. rewrite (proj2 N) in E.
  pose proof (inv _ _ H 107691 295 76 89897 _ ltac:(vm_compute;reflexivity) E) as J.
  pose proof (TrapPriority.kind_eq _ _ H 200440 551 8 ltac:(vm_compute;reflexivity) ltac:(lia)) as X.
  rewrite K in X.
  pose proof (CsrIrq.land d st H 200455 225 7 200440 206082 _ _
    ltac:(vm_compute;reflexivity) X P) as Y.
  exact (CsrIrq.land d st H 200468 296 378 200455 107691 _ _
    ltac:(vm_compute;reflexivity) Y J).
Qed.
End Run.

Theorem order start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  Slots.slot (env (S j)) = 0%nat ->
  let old := fst (snapshots j) in
  normal old -> kind old 0 = 8 ->
  word (fst (snapshots (S j))) 104064 = 65535.
Proof.
  intros L Z old N K. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A D]]].
  apply (head_selected _ _ H).
  - destruct (D _ _ _ Slots.selector_row) as [z [Q T]].
    change (sfind 20 (env (S j)) = value 3 z) in T.
    change (0 <= z < 8) in Q.
    unfold Slots.slot, word in Z. rewrite T in Z. change (Z.to_nat z = 0%nat) in Z.
    assert (z = 0) by lia. subst z.
    apply (selector _ _ H 0 ltac:(lia)).
    exact (eq_trans (A _ _ _ Slots.selector_row) T).
  - intros f p n U. unfold input_at in U.
    destruct (row_at inputs p n) as [[a w b opt e]|] eqn:E; [|contradiction].
    destruct opt; [contradiction|]. change (a=f) in U. subst f.
    destruct (D _ _ _ E) as [v [_ V]]. eexists. exact (eq_trans (A _ _ _ E) V).
  - destruct (DutEdge.at_edge _ _ _ _ L) as [q [M U]].
    pose proof (head_data q old M K N) as B.
    unfold flag,word.
    rewrite (EdgeRetire.capture _ _ _ 232164 1 200468 846 198 296 378 M U
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)).
    fold old. rewrite (WbBase.observed_pin _ _ _ _ _ B). reflexivity.
Qed.
End FenceOrder.
