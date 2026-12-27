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
From Huma Require Import HumaDutFenceNextOrder HumaDutFenceNextDecode.
From Huma Require Import HumaDutFenceNextTrace HumaDutRobDoneLanes HumaDutRobDone.
Module FenceSlot.
Import RobFlags RobPermit LoadDecode.
Definition barrier k := k = 8 \/ k = 13 \/ k = 12.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma kind_eq i a p n v :
  proper 5 (row i 0) ->
  row_at cells p n = Some (eqn a (test (tap_expr 5 (row i 0)) (RV.lit 5 v))) ->
  0<=v<32 -> B a (kind st i =? v).
Proof.
  intros P T N. apply (compute _ _ H _ _ _ _ _ _ T).
  destruct (good_tap d st H 5 (row i 0) ltac:(lia) P) as [U V].
  unfold test,ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in V. rewrite V.
  change (value 1 (Z.land ((Z.b2z (pick st 5 (row i 0) mod 2^5 =? v mod 32) mod 2) mod 2) 1) =
    value 1 (Z.b2z (pick st 5 (row i 0) =? v))).
  rewrite (Z.mod_small _ _ U),(Z.mod_small _ _ N). destruct (_ =? _);reflexivity.
Qed.
Lemma marker i a b c m p n q r u :
  proper 5 (row i 0) ->
  row_at cells p n = Some (eqn a (test (tap_expr 5 (row i 0)) (RV.lit 5 8))) ->
  row_at cells p (S n) = Some (eqn b (test (tap_expr 5 (row i 0)) (RV.lit 5 13))) ->
  row_at cells p (S (S n)) = Some (eqn c (test (tap_expr 5 (row i 0)) (RV.lit 5 12))) ->
  row_at cells q r = Some (eqn m (VExprBinOp VBinBOr (node a) (node b))) ->
  row_at cells 247 u = Some (eqn (fence (names i)) (VExprBinOp VBinBOr (node m) (node c))) ->
  barrier (kind st i) -> flag st (fence (names i)) = true.
Proof.
  intros P X Y Z0 M L T.
  pose proof (gate_or d st H _ _ _ _ _ _ _ M
    (kind_eq i _ _ _ 8 P X ltac:(lia)) (kind_eq i _ _ _ 13 P Y ltac:(lia))) as R.
  pose proof (gate_or d st H _ _ _ _ _ _ _ L R
    (kind_eq i _ _ _ 12 P Z0 ltac:(lia))) as U.
  rewrite (ReadRoute.bit_value _ _ _ _ U). destruct T as [->|[->| ->]];reflexivity.
Qed.
Lemma marked i : (i<8)%nat -> barrier (kind st i) -> flag st (fence (names i)) = true.
Proof.
  intro N. destruct i as [|[|[|[|[|[|[|[|i]]]]]]]]; [| | | | | | | |lia].
  - apply (marker 0 58210 58211 58213 58212 218 281 222 261 151); vm_compute;repeat constructor;discriminate.
  - apply (marker 1 58241 58242 58244 58243 218 694 225 12 181); vm_compute;repeat constructor;discriminate.
  - apply (marker 2 58274 58275 58277 58276 219 78 228 12 204); vm_compute;repeat constructor;discriminate.
  - apply (marker 3 58305 58306 58308 58307 219 483 231 12 227); vm_compute;repeat constructor;discriminate.
  - apply (marker 4 58337 58338 58340 58339 219 890 234 12 250); vm_compute;repeat constructor;discriminate.
  - apply (marker 5 58368 58370 58372 58371 220 313 237 12 273); vm_compute;repeat constructor;discriminate.
  - apply (marker 6 58400 58401 58403 58402 220 724 240 12 296); vm_compute;repeat constructor;discriminate.
  - apply (marker 7 58432 58433 58435 58434 221 161 243 12 319); vm_compute;repeat constructor;discriminate.
Qed.
End Run.

Theorem at_head start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  let old := fst (snapshots j) in
  Priority.event (env j) (env (S j)) old i ->
  barrier (kind old i) -> i=0%nat.
Proof.
  intros L I old V K.
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  destruct (RobDone.event _ _ _ _ _ L V) as [_ [_ [A [_ [P F]]]]].
  destruct (RobDone.single old) eqn:S.
  - unfold RobDone.single in S. apply orb_true_iff in S as [T|T].
    + exact (A T).
    + exact (proj1 (F T)).
  - pose proof (proj2 (proj1 (proj2 (P S) i (Nat.le_refl i)))) as M.
    fold old in M. rewrite (marked d old H i I K) in M. discriminate.
Qed.
Definition commit old i k := kind old i = k /\ flag old 89897 = false.
Definition alignment old st i :=
  accepted st = true -> flag st 104581 = true ->
  (hit st 15 = true -> commit old i 8) /\
  (hit st 4111 = true -> commit old i 13) /\
  (FenceDecode.sf_hit st = true -> flag st 74394 = true -> commit old i 12).

Theorem contract start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) old i ->
  alignment old st i -> FenceTrace.contract st i.
Proof.
  intros L old st i V A. apply (FenceRefine.contract _ _ _ _ L V).
  pose proof (at_head _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) V) as S.
  intros B C. destruct (A B C) as [F [G J]]. split;[|split].
  - intro X. split;[apply S;left;exact (proj1 (F X))|exact (F X)].
  - intro X. split;[apply S;right;left;exact (proj1 (G X))|exact (G X)].
  - intros X Y. split;[apply S;right;right;exact (proj1 (J X Y))|exact (J X Y)].
Qed.
End FenceSlot.
