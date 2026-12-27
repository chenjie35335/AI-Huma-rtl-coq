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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutLoadFetch HumaDutEdgeRetire.
From Huma Require Import HumaDutLoadCore HumaDutFetchLine HumaDutRobFlags HumaDutMemoryValid
  HumaDutCsrIrq HumaDutWalkBank2 HumaDutPriority HumaDutPc.
From Huma Require Import HumaDutFetchValid HumaDutWalkBank0 HumaDutWalkBank1.
From Huma Require Import HumaDutReadRoute HumaDutReadTree HumaDutArbBus.
Import LoadLogic.
From Huma Require Import HumaDutWalkNextGate.
Import WalkGate ArbBus.
Module WalkRef.
(* port = instruction or data. top = SATP root or a pointer read from L1. *)
Definition va_tap (ins top:bool) :=
  let off := Some (if top then 22 else 12) in
  if ins then Tap 104617 32 off 105 115 else Tap 212615 32 off 827 875.
Definition table_tap (ins top:bool) :=
  if top then Tap 232800 32 (Some 0) 846 834
  else if ins then Tap 104445 32 (Some 10) 105 107
       else Tap 104268 32 (Some 10) 105 101.
Definition query ins top :=
  Cat (Wire 20 (table_tap ins top)) (Cat (Wire 10 (va_tap ins top)) (Zero 2)).
Definition address st ins top := val st (query ins top).
Lemma valid_query ins top : valid (query ins top).
Proof. destruct ins,top;vm_compute;repeat constructor;discriminate. Qed.
Definition fetch_pa st := if enabled_i st then word st 224608 else word st 104617.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation G := (good d st 32).
Hypotheses (V:B 104581 true) (N:B 208728 false).
Lemma zero : G (RV.lit 32 0) 0.
Proof. split;[lia|reflexivity]. Qed.
Lemma get k p n : located p n k 32 -> G (node k) (word st k).
Proof. exact (PhysicalPc.get d st H k 32 p n). Qed.
Lemma drive k p n g a b (x:bool) y z :
  row_at cells p n = Some (assignment k 32 (VExprCond (node g) a b)) ->
  B g x -> G a y -> G b z -> G (node k) (if x then y else z).
Proof. intros T X Y Z. exact (LoadLogic.mux d st H _ _ _ _ _ _ _ _ _ _ T ltac:(lia) X Y Z). Qed.
Lemma measured k p n a : located p n k 32 -> G (node k) a -> word st k = a.
Proof.
  intros L [_ A]. change (rd d st k = value 32 a) in A.
  rewrite (proj1 (typed _ _ H _ _ _ _ L)) in A. unfold word. rewrite A. reflexivity.
Qed.
Lemma path k p n q l m a x :
  row_at cells p n = Some (assignment k 32 (VExprCond (node 208728) (RV.lit 32 0) (node q))) ->
  row_at cells l m = Some (assignment q 32 (VExprCond (node 104581) (node a) (RV.lit 32 0))) ->
  G (node a) x -> word st k = x.
Proof.
  intros X Y Z. apply (measured k p n);[unfold located;rewrite X;split;reflexivity|].
  exact (drive _ _ _ _ _ _ _ _ _ X N zero (drive _ _ _ _ _ _ _ _ _ Y V Z zero)).
Qed.
Lemma query_value ins top : G (expr (query ins top)) (address st ins top).
Proof. exact (evaluate _ _ _ H (valid_query _ _)). Qed.
Lemma addresses :
  (ask_d st = true -> word st 100166 = address st false true) /\
  (ask_d0 st = true -> word st 100188 = address st false false) /\
  (enabled_i st = true -> word st 100207 = address st true true) /\
  (ask_i0 st = true -> word st 100226 = address st true false) /\
  word st 100039 = fetch_pa st.
Proof.
  destruct (satp_bits _ _ H) as [I D].
  pose proof (tap_bit _ _ H 209290 268 519 ltac:(vm_compute;auto)) as T.
  pose proof (tap_bit _ _ H 212934 131 54 ltac:(vm_compute;auto)) as P.
  pose proof (tap_bit _ _ H 208830 131 55 ltac:(vm_compute;auto)) as F.
  Unshelve. split; [|shelve].
  unfold ask_d. rewrite andb_true_iff. intros [U W]. rewrite U in T. rewrite W in D.
    apply (path 100166 828 891 99934 828 780 99441 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)).
    exact (drive 99441 828 671 209290 (node 99359) (RV.lit 32 0) true _ _ ltac:(vm_compute;reflexivity) T
      (drive 99359 828 562 99402 (expr (query false true)) (RV.lit 32 0) true _ _
       ltac:(vm_compute;reflexivity) D (query_value false true) zero) zero).
  Unshelve. split; [|shelve].
  unfold ask_d0. rewrite !andb_true_iff. intros [U [W J]]. rewrite U in T. rewrite W in D. rewrite J in P.
    apply (path 100188 828 893 99957 828 782 99461 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)).
    exact (drive 99461 828 673 209290 (node 99403) (RV.lit 32 0) true _ _ ltac:(vm_compute;reflexivity) T
      (drive 99403 828 564 99402 (node 99345) (RV.lit 32 0) true _ _ ltac:(vm_compute;reflexivity) D
      (drive 99345 827 979 212934 (expr (query false false)) (RV.lit 32 0) true _ _
        ltac:(vm_compute;reflexivity) P (query_value false false) zero) zero) zero).
  Unshelve. split; [|shelve].
  intro U. rewrite U in I.
    apply (path 100207 161 51 99544 115 29 224609 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)).
    exact (drive 224609 109 844 208733 (expr (query true true)) (RV.lit 32 0) true _ _
      ltac:(vm_compute;reflexivity) I (query_value true true) zero).
  Unshelve. split; [|shelve].
  unfold ask_i0. rewrite andb_true_iff. intros [U W]. rewrite U in I. rewrite W in F.
    apply (path 100226 161 53 99554 157 211 224611 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)).
    exact (drive 224611 156 155 208733 (node 224606) (RV.lit 32 0) true _ _ ltac:(vm_compute;reflexivity) I
      (drive 224606 133 468 208830 (expr (query true false)) (RV.lit 32 0) true _ _
       ltac:(vm_compute;reflexivity) F (query_value true false) zero) zero).
  Unshelve. pose proof (get 104617 105 115 ltac:(vm_compute;auto)) as PC.
    apply (measured 100039 190 107 _ ltac:(vm_compute;auto)).
    exact (drive 100039 190 107 208728 (node 104617) (node 99578) false _ _ ltac:(vm_compute;reflexivity) N PC
      (drive 99578 167 93 104581 (node 224612) (node 104617) true _ _ ltac:(vm_compute;reflexivity) V
      (drive 224612 162 370 208733 (node 224608) (node 104617) _ _ _ ltac:(vm_compute;reflexivity) I
        (get 224608 161 439 ltac:(vm_compute;auto)) PC) PC)).
Qed.
End Run.
End WalkRef.
