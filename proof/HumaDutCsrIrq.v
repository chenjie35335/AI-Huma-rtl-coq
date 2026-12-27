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
From Huma Require Import HumaDutLoadCore HumaDutEdge HumaDutEdgeRetire HumaDutCsrEvent.
Import LoadLogic PhysicalEvent.
Module CsrIrq.
(* Unlike the reference, HUMA accepts only at an interruptible ROB edge.
   56995 and 56996 reduce the two sets of eligible interrupt sources. *)
Definition taken st := flag st 58457 && (flag st 56995 || flag st 56996).
Definition synchronous st := flag st 58453 && flag st 89876 && (flag st 89894 || flag st 89877).
Definition pending st i := bitSlice (word st 208663) i (i+1) =? 1.
Definition cause st :=
  if pending st 11 then 11 else if pending st 3 then 3 else
  if pending st 7 then 7 else if pending st 9 then 9 else
  if pending st 1 then 1 else if pending st 5 then 5 else 0.
Definition arbitration old st :=
  taken old = raised (cause st) /\
  (taken old = false -> synchronous old = flag st 99521).
Section Sample.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation G := (good d st).
Lemma land k p n a b x y :
  row_at cells p n = Some (eqn k (VExprBinOp VBinLAnd (node a) (node b))) ->
  B a x -> B b y -> B k (x && y).
Proof.
  intros T X Y. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
  unfold PhysicalGuard.read in X,Y. rewrite X,Y. destruct x,y;reflexivity.
Qed.
Lemma lor k p n a b x y :
  row_at cells p n = Some (eqn k (VExprBinOp VBinLOr (node a) (node b))) ->
  B a x -> B b y -> B k (x || y).
Proof.
  intros T X Y. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
  unfold PhysicalGuard.read in X,Y. rewrite X,Y. destruct x,y;reflexivity.
Qed.
Lemma actual : B 58447 (taken st) /\ B 89897 (taken st || synchronous st).
Proof.
  pose proof (tap_bit _ _ H 58457 32 477 ltac:(vm_compute;auto)) as X58457.
  pose proof (tap_bit _ _ H 56995 104 632 ltac:(vm_compute;auto)) as X56995.
  pose proof (tap_bit _ _ H 56996 108 87 ltac:(vm_compute;auto)) as X56996.
  pose proof (tap_bit _ _ H 58453 279 522 ltac:(vm_compute;auto)) as X58453.
  pose proof (tap_bit _ _ H 89876 268 463 ltac:(vm_compute;auto)) as X89876.
  pose proof (tap_bit _ _ H 89894 250 235 ltac:(vm_compute;auto)) as X89894.
  pose proof (tap_bit _ _ H 89877 218 289 ltac:(vm_compute;auto)) as X89877.
  pose proof (gate_or _ _ H 56997 114 775 56995 56996 _ _ ltac:(vm_compute;reflexivity) X56995 X56996) as X56997.
  pose proof (land 58447 118 381 58457 56997 _ _ ltac:(vm_compute;reflexivity) X58457 X56997) as X58447.
  change (B 58447 (taken st)) in X58447. split; [exact X58447|].
  pose proof (lor 58454 286 41 58447 58453 _ _ ltac:(vm_compute;reflexivity) X58447 X58453) as X58454.
  pose proof (lor 89878 269 585 89876 58447 _ _ ltac:(vm_compute;reflexivity) X89876 X58447) as X89878.
  pose proof (land 89879 287 110 58454 89878 _ _ ltac:(vm_compute;reflexivity) X58454 X89878) as X89879.
  pose proof (lor 89895 251 83 89894 58447 _ _ ltac:(vm_compute;reflexivity) X89894 X58447) as X89895.
  pose proof (lor 89896 266 46 89895 89877 _ _ ltac:(vm_compute;reflexivity) X89895 X89877) as X89896.
  pose proof (land 89897 288 72 89879 89896 _ _ ltac:(vm_compute;reflexivity) X89879 X89896) as X89897.
  revert X89897. unfold synchronous.
  destruct (taken st), (flag st 58453), (flag st 89876), (flag st 89894), (flag st 89877);auto.
Qed.
Definition priority i := tap_expr 1 (Tap 208663 32 (Some i) 117%nat 534%nat).
Lemma pick_irq k p n i e x :
  row_at cells p n = Some (assignment k 4 (VExprCond (priority i) (RV.lit 4 i) e)) ->
  0 <= i < 16 -> G 4 e x -> G 4 (node k) (if pending st i then i else x).
Proof.
  intros T I [W X].
  pose proof (good_tap _ _ H 1 (Tap 208663 32 (Some i) 117%nat 534%nat)
    ltac:(lia) ltac:(split;[vm_compute;auto|cbn;lia])) as [R V].
  cbn [pick offset key] in R,V. change (0 <= bitSlice (word st 208663) i (i+1) < 2) in R.
  assert (P : 0 <= (if pending st i then i else x) < 2^4)
    by (destruct (pending st i);[exact I|exact W]).
  split; [exact P|]. apply (compute _ _ H _ _ _ _ _ _ T).
  apply resize_same; [lia|exact P|].
  unfold ev,priority. cbn [evalExpr]. fold (ev d st). rewrite V,X.
  unfold pending. remember (bitSlice (word st 208663) i (i+1)) as b.
  assert (b=0 \/ b=1) as [-> | ->] by lia;reflexivity.
Qed.
Lemma code : DutTrace.signal st 208710 4 (cause st).
Proof.
  assert (Z0 : G 4 (RV.lit 4 0) 0) by (split;[lia|reflexivity]).
  pose proof (pick_irq 208668 120 237 5 (RV.lit 4 0) _ ltac:(vm_compute;reflexivity) ltac:(lia) Z0) as X208668.
  pose proof (pick_irq 208683 123 526 1 (node 208668) _ ltac:(vm_compute;reflexivity) ltac:(lia) X208668) as X208683.
  pose proof (pick_irq 208686 128 468 9 (node 208683) _ ltac:(vm_compute;reflexivity) ltac:(lia) X208683) as X208686.
  pose proof (pick_irq 208691 130 462 7 (node 208686) _ ltac:(vm_compute;reflexivity) ltac:(lia) X208686) as X208691.
  pose proof (pick_irq 208708 132 731 3 (node 208691) _ ltac:(vm_compute;reflexivity) ltac:(lia) X208691) as X208708.
  pose proof (pick_irq 208710 134 46 11 (node 208708) _ ltac:(vm_compute;reflexivity) ltac:(lia) X208708) as X208710.
  split; [exact (proj1 X208710)|].
  rewrite <- (proj1 (typed _ _ H 134 46 208710 4 ltac:(vm_compute;auto))). exact (proj2 X208710).
Qed.
Lemma history next : DutEdge.updates d st next ->
  DutTrace.signal next 232765 1 (Z.b2z (taken st || synchronous st)) /\
  DutTrace.signal next 232766 1 (Z.b2z (taken st)).
Proof.
  intro U. destruct actual as [I E].
  destruct (PhysicalGuard.field _ _ _ _ I) as [A X].
  destruct (PhysicalGuard.field _ _ _ _ E) as [B1 Y].
  split.
  - split;[exact B1|]. rewrite (EdgeRetire.capture _ _ _ 232765 1 89897 846 799 288 72 H U
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)). exact Y.
  - split;[exact A|]. rewrite (EdgeRetire.capture _ _ _ 232766 1 58447 846 800 118 381 H U
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)). exact X.
Qed.
End Sample.
Theorem event start env snapshots k :
  DutTrace.legal start env snapshots (S k) ->
  let old := fst (snapshots k) in let st := fst (snapshots (S k)) in
  arbitration old st -> PhysicalEvent.sources st.
Proof.
  intros L old st [I S].
  destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  destruct (at_edge _ _ _ _ L) as [d' F].
  destruct (history d old H st U) as [X Y].
  exists (cause st), (flag st 99521). split; [exact (code _ _ F)|].
  split; [exact (PhysicalGuard.field _ _ _ _ (tap_bit _ _ F 99521 831 429 ltac:(vm_compute;auto)))|].
  rewrite <- I. split; [|exact Y].
  destruct (taken old); [exact X|now rewrite <- (S eq_refl)].
Qed.
End CsrIrq.
