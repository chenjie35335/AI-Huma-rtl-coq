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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutLoadCore HumaDutParcels.
Import Bus LoadLogic.
From Huma Require Import HumaDutWalkPorts HumaDutWalkBank0 HumaDutWalkBank1 HumaDutWalkBank2.
Import WalkPorts.
From Huma Require Import HumaDutWalkTrace HumaDutFence HumaDutFetchValid HumaDutLoadDecode
  HumaDutInterrupt HumaDutPriority HumaDutCsrIrq HumaDutCsrEvent HumaDutEdgeRetire
  HumaDutChecker HumaDutReadRoute HumaDutPc HumaDutReadTrace.
Module IrqFront.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis IRQ:flag st 208728 = true.
Lemma quiet k p n w a q r :
  row_at cells p n = Some (assignment k w (VExprCond (node 208728) (RV.lit w 0) (node a))) ->
  located q r a w -> 0<w -> word st k = 0.
Proof.
  intros X T W. pose proof (tap_bit d st H 208728 160 14 ltac:(vm_compute;auto)) as B.
  rewrite IRQ in B. destruct (PhysicalPc.get _ _ H a w q r T) as [M N].
  assert (Z0 : good d st w (RV.lit w 0) 0).
  { split;[split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity]. }
  pose proof (proj2 (LoadLogic.mux d st H _ _ _ _ _ _ _ true _ _ X W B Z0 (conj M N))) as Y.
  change (rd d st k = value w 0) in Y.
  rewrite (read_eq _ _ _ (proj1 (lookup _ _ H _ _ _ X))) in Y.
  change (sfind k st = value w 0) in Y.
  unfold word. rewrite Y. reflexivity.
Qed.
Lemma fetch : word st 100065 = 0.
Proof. exact (quiet 100065 167 88 1 99570 162 366 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)). Qed.
Lemma no_match : flag st 206619 = true \/ LoadDecode.accepted st = true -> False.
Proof.
  intros [A|A].
  - pose proof (tap_bit _ _ H 100065 167 88 ltac:(vm_compute;auto)) as X.
    assert (Z0 : flag st 100065 = false) by (unfold flag;rewrite fetch;reflexivity).
    rewrite Z0 in X.
    pose proof (gate_and _ _ H 206599 190 103 100065 206604 _ _ ltac:(vm_compute;reflexivity)
      X (tap_bit _ _ H 206604 0 482 ltac:(vm_compute;auto))) as Y.
    pose proof (gate_and _ _ H 206619 193 302 206599 206615 _ _ ltac:(vm_compute;reflexivity)
      Y (tap_bit _ _ H 206615 191 80 ltac:(vm_compute;auto))) as Z.
    rewrite (ReadRoute.bit_value _ _ _ _ Z) in A. discriminate A.
  - unfold LoadDecode.accepted in A. rewrite IRQ in A. discriminate A.
Qed.
Lemma walk i : source st i pav = 0 -> WalkTrace.contract st i.
Proof.
  intro V. unfold WalkTrace.contract,flag.
  rewrite (quiet 100163 828 783 1 99931 828 674 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)),
    (quiet 100179 828 892 1 99946 828 781 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)),
    (quiet 100193 161 50 1 99528 109 842 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)),
    (quiet 100216 161 52 1 99547 156 156 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)),
    fetch,V. repeat split;discriminate.
Qed.
Lemma fence i : FenceTrace.contract st i.
Proof.
  unfold FenceTrace.contract,flag.
  rewrite (quiet 100111 250 389 16 99872 247 357 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)),
    (quiet 100127 246 96 1 99930 221 662 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)),
    (quiet 100130 247 364 1 99928 246 97 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)).
  split;[contradiction|split;discriminate].
Qed.
End Run.
Theorem front start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) old i -> Interrupt.both old st ->
  PhysicalChecker.matching old st i /\ WalkTrace.contract st i /\ FenceTrace.contract st i.
Proof.
  intros L old st i E [D R]. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  assert (I : flag st 208728 = true) by
    (rewrite (Interrupt.selected d st H (proj2 (EdgeRetire.active_iff _ _ _ _ L) E));exact R).
  refine (conj (fun B => False_rect _ (no_match _ _ H I B)) (conj (walk _ _ H I _ _) (fence _ _ H I _))).
  pose proof (FetchValid.previous _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E) as F.
  fold old st in F. rewrite D in F. exact F.
Qed.
Lemma parcels start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in
  Interrupt.both (fst (snapshots j)) st ->
  forall n, (n<2)%nat -> passes st n.
Proof.
  intros L st [D R] n N. apply (PhysicalEvent.when_active _ _ _ _ n L ltac:(lia)). intro A.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  assert (I : flag st 208728 = true) by (rewrite (Interrupt.selected d st H A);exact R).
  destruct n as [|[|n]];[| |lia];constructor;[|constructor| |constructor]; intro G;exfalso;
    apply (no_match d st H I);left.
  - exact (require _ _ H 362346 0 198 94 334332 197 60 102860 196 21 206623 193 302 206619
      ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G).
  - exact (require _ _ H 362348 2 198 95 334330 197 61 102882 196 21 206623 193 302 206619
      ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G).
Qed.
End IrqFront.
