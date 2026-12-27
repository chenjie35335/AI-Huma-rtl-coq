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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutLoadAddress.
Module StqStaTrRows.
Record reply := Reply { success:pin; fault:pin; address:pin; io:pin }.
Definition r0 := Reply (Pin 96045 801 396) (Pin 96048 801 397) (Pin 285417 802 44) (Pin 96054 803 27).
Definition r1 := Reply (Pin 96061 805 155) (Pin 96064 805 156) (Pin 284893 806 190) (Pin 96071 806 701).
Definition r2 := Reply (Pin 96078 807 392) (Pin 96081 807 393) (Pin 284378 808 226) (Pin 96087 808 979).
Definition well r :=
  at_pin (success r) 1 /\ at_pin (fault r) 1 /\ at_pin (address r) 32 /\ at_pin (io r) 1.
Lemma ok : well r0 /\ well r1 /\ well r2.
Proof. vm_compute. repeat constructor. Qed.
Definition expr r := join 35 33 (join 2 1 (ref (success r)) (ref (fault r)))
  (join 33 1 (ref (address r)) (ref (io r))).
Record tree := Tree { h0:pin; h1:pin; h2:pin; v0:pin; v1:pin; v2:pin; p0:pin; p1:pin }.
Definition cache :=
  let b514 := bank 514 in
  let b515 := bank 515 in
  let b518 := bank 518 in
  let b520 := bank 520 in
  let b521 := bank 521 in
  let b803 := bank 803 in
  let b806 := bank 806 in
  let b809 := bank 809 in
  fun p n => nth_error (
    if Z.of_nat p =? 514 then b514 else
    if Z.of_nat p =? 515 then b515 else
    if Z.of_nat p =? 518 then b518 else
    if Z.of_nat p =? 520 then b520 else
    if Z.of_nat p =? 521 then b521 else
    if Z.of_nat p =? 803 then b803 else
    if Z.of_nat p =? 806 then b806 else
    if Z.of_nat p =? 809 then b809 else
    bank p) n.
Lemma cached p n : cache p n = row_at cells p n.
Proof.
  unfold cache. enough (forall p, nth_error (bank p) n = row_at cells p n) as T.
  { repeat match goal with
    | |- context[if Z.of_nat p =? ?k then _ else _] =>
      destruct (Z.of_nat p =? k) eqn:?; [replace p with (Z.to_nat k) by
        (match goal with E : (Z.of_nat p =? k) = true |- _ => apply Z.eqb_eq in E;lia end);apply T|]
    end. apply T. }
  clear p. intro p. unfold bank,row_at. destruct (nth_error cells p) as [s|];[destruct (RV.decode s)|];
    try reflexivity;destruct n;reflexivity.
Qed.
Definition cell p n := Pin (match cache p n with Some r => RV.lhs r | None => 0 end) p n.
Definition discover n :=
  let j:=Z.of_nat n in let k:=if j <? 60 then j else j-64 in
  Tree (cell 514 (214+n)) (cell 514 (373+n)) (cell 515 (94+n))
    (cell 518 (147+n)) (cell 520 (235+n)) (cell 521 (649+n))
    (cell 803 (Z.to_nat (243-k))) (cell 806 (Z.to_nat (786-k))).
Definition tab := Eval vm_compute in map discover (seq 0 64).
Definition gates q := nth (Z.to_nat q) tab (discover 0).
Definition allow v p := VExprBinOp VBinLAnd (ref v) (slice p 35 34 1).
Definition tested_at f q :=
  let t:=gates q in let u:=port_at q in
  member f (h0 t) 1 /\ member f (h1 t) 1 /\ member f (h2 t) 1 /\
  route_eq f (v0 t) 1 (VExprCond (ref (h0 t)) (RV.lit 1 1) (RV.lit 1 0)) /\
  route_eq f (v1 t) 1 (VExprCond (ref (h1 t)) (RV.lit 1 1) (ref (v0 t))) /\
  route_eq f (v2 t) 1 (VExprCond (ref (h2 t)) (RV.lit 1 1) (ref (v1 t))) /\
  route_eq f (p0 t) 35 (VExprCond (ref (h0 t)) (expr r0) (RV.lit 35 0)) /\
  route_eq f (p1 t) 35 (VExprCond (ref (h1 t)) (expr r1) (ref (p0 t))) /\
  route_eq f (response_payload u) 35 (VExprCond (ref (h2 t)) (expr r2) (ref (p1 t))) /\
  route_eq f (response u) 1 (allow (v2 t) (response_payload u)).
Definition tested ns := fold_right (fun n P => tested_at cache (Z.of_nat n) /\ P) True ns.
Lemma checked : tested (seq 0 64).
Proof. vm_compute. do 64 (split;[repeat constructor|]). exact I. Qed.
Lemma ext (f g:nat -> nat -> option RV.equation) q :
  (forall p n, f p n = g p n) -> tested_at f q -> tested_at g q.
Proof. intros E C. unfold tested_at,member,route_eq in *. repeat rewrite E in C. exact C. Qed.
Lemma valid q : 0 <= q < 64 -> tested_at (row_at cells) q.
Proof.
  intro Q. apply (ext _ _ _ cached).
  assert (N : In (Z.to_nat q) (seq 0 64)) by (apply in_seq;lia).
  pose proof checked as K. revert N K. generalize (seq 0 64).
  induction l as [|n ns IH];[contradiction|]. intros [E|N] [P R].
  - rewrite E,Z2Nat.id in P by lia. exact P.
  - now apply IH.
Qed.
End StqStaTrRows.
