From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutStqPack HumaDutStqWrite HumaDutExLoadRob.
Module ExLoadFlops.
Import StqPack ExLoadRob.
Definition image := L 329545 843 655.
Definition src q o := t image 13312 (start q+o).
Definition latch rs q delta off w :=
  let k := base q + delta in
  nth_error rs (Z.to_nat (k-234641)) =
    Some (RV.Eqn k w true None (RV.resize w (tap_expr w (src q off)))).
Definition tested rs q := latch rs q 2 38 32 /\ latch rs q 5 0 6 /\ latch rs q 0 6 32.
Definition all rs ns := fold_right (fun n P => tested rs (Z.of_nat n) /\ P) True ns.
Lemma checked : all (bank 848) (seq 0 128).
Proof. vm_compute;do 128 (split;[repeat constructor|]);exact I. Qed.
Lemma certified q : 0 <= q < 128 -> tested (bank 848) q.
Proof.
  intro Q. assert (N : In (Z.to_nat q) (seq 0 128)) by (apply in_seq;lia).
  pose proof checked as C. revert N C. generalize (seq 0 128).
  induction l as [|n ns IH];[contradiction|]. intros [E|N] [P R].
  - rewrite E,Z2Nat.id in P by lia. exact P.
  - now apply IH.
Qed.
Lemma cached n : nth_error (bank 848) n = row_at cells 848 n.
Proof. unfold bank,row_at. destruct (nth_error cells 848) as [s|];[destruct (RV.decode s)|];
  try reflexivity;destruct n;reflexivity. Qed.
Lemma edge d st after q delta o w :
  observed d st -> DutEdge.updates d st after ->
  0 <= q < 128 -> 0 < w -> 0 <= o -> o+w <= 104 ->
  latch (bank 848) q delta o w ->
  word after (base q+delta) = StqWrite.cut (word st (id image)) (start q+o) w.
Proof.
  intros H U Q W A B X. unfold latch in X. rewrite cached in X.
  assert (L : atwidth image 13312) by (vm_compute;auto).
  assert (P : proper w (src q o)).
  { split; [exact L|]. change (0 <= start q + o /\ start q + o + w <= 13312 /\ 13312 < 2^32).
    unfold start;lia. }
  destruct (good_tap _ _ H w _ W P) as [N E].
  pose proof (Pack.resize_same d st _ _ _ W N E) as R.
  pose proof (U _ _ _ X eq_refl eq_refl _ R) as V. cbn [RV.lhs] in V.
  unfold word. rewrite V. reflexivity.
Qed.
Lemma projected startState env snapshots j q delta o w :
  DutTrace.legal startState env snapshots (S j) -> 0 <= q < 128 ->
  0 < w -> 0 <= o -> o+w <= 104 ->
  field_at q o delta w = true -> latch (bank 848) q delta o w ->
  StqWrite.cut (item (fst (snapshots (S j))) q) o w =
    StqWrite.cut (word (fst (snapshots j)) (id image)) (start q + o) w.
Proof.
  intros L Q W O B F X. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  unfold StqWrite.cut. rewrite (field_value _ _ _ _ _ w Q F ltac:(lia) ltac:(lia)).
  rewrite (edge _ _ _ _ _ _ _ H U Q W O B X). apply Z.mod_small.
  unfold StqWrite.cut. rewrite bitSlice_alt by (unfold start;lia). unfold bitSlice'.
  replace (start q + o + w - (start q + o)) with w by lia. apply Z.mod_pos_bound.
  apply Z.pow_pos_nonneg;lia.
Qed.
End ExLoadFlops.
