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
From Huma Require Import HumaDutStqTrace HumaDutLoadAddress.
Module StqUpdate.
(* Decode each shared page once for all 64 write ports. *)
Definition cache :=
  let b308 := bank 308 in
  let b313 := bank 313 in
  let b320 := bank 320 in
  let b324 := bank 324 in
  let b486 := bank 486 in
  let b492 := bank 492 in
  let b501 := bank 501 in
  let b809 := bank 809 in
  let b810 := bank 810 in
  let b856 := bank 856 in
  let b857 := bank 857 in
  fun p n => nth_error (
    if Z.of_nat p =? 308 then b308 else
    if Z.of_nat p =? 313 then b313 else
    if Z.of_nat p =? 320 then b320 else
    if Z.of_nat p =? 324 then b324 else
    if Z.of_nat p =? 486 then b486 else
    if Z.of_nat p =? 492 then b492 else
    if Z.of_nat p =? 501 then b501 else
    if Z.of_nat p =? 809 then b809 else
    if Z.of_nat p =? 810 then b810 else
    if Z.of_nat p =? 856 then b856 else
    if Z.of_nat p =? 857 then b857 else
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
Definition store_reg k :=
  if k <? 248067 then Pin k 856 (Z.to_nat (k-246510))
  else Pin k 857 (Z.to_nat (k-248067)).
Record wires := Wires {
  update : pin; alloc : pin; fresh : pin; virtual : pin; physical : pin; newdata : pin;
  newfunc : pin; tag : pin; std : pin; std_payload : pin; sta : pin; sta_payload : pin;
  response : pin; response_payload : pin; stale : pin }.
Definition discover q :=
  let j := if q <? 60 then q else q-64 in
  Wires (if j <? 16 then cell 810 (Z.to_nat (47-3*j)) else cell 809 (Z.to_nat (767-3*j)))
   (cell 486 (Z.to_nat (685+q))) (cell 501 (Z.to_nat (447-j)))
   (cell 324 (Z.to_nat (137+4*q))) (cell 809 (Z.to_nat (538-5*j)))
   (cell 324 (Z.to_nat (398+q))) (cell 324 (Z.to_nat (138+4*q)))
   (cell 492 (Z.to_nat (50+3*q))) (cell 308 (Z.to_nat (349+q)))
   (cell 320 (Z.to_nat (419+q))) (cell 308 (Z.to_nat (if q =? 0 then 146 else 147+q)))
   (cell 320 (Z.to_nat (155+q))) (cell 809 (Z.to_nat (211-2*j)))
   (cell 809 (Z.to_nat (71-j))) (cell 313 (Z.to_nat (if q =? 0 then 59 else 60+4*q))).
Definition all := Eval vm_compute in map (fun i => discover (Z.of_nat i)) (seq 0 64).
Definition port_at q := nth (Z.to_nat q) all (discover 0).
Definition old q d := store_reg (base q + d).
Definition read_field p w o := Tap (id p) w (Some o) (pg p) (ix p).
Definition slice p w o n := tap_expr n (read_field p w o).
Definition bundle t :=
  VExprCond (ref (alloc t))
    (join 106 10 (RV.lit 96 0) (join 10 7 (slice (fresh t) 44 0 3) (RV.lit 7 0)))
    (join 106 74 (ref (virtual t)) (join 74 10 (join 64 32 (ref (physical t)) (ref (newdata t)))
        (join 10 7 (ref (newfunc t)) (ref (tag t))))).
Definition member f p w :=
  match f (pg p) (ix p) with
  | Some (RV.Eqn j u _ None _) => j = id p /\ u = w
  | _ => False end.
Definition route_eq f p w e := f (pg p) (ix p) = Some (assignment (id p) w e).
Definition latch f q t d o w :=
  let a := old q d in
  id a = base q + d /\ member f a w /\ f (pg a) (ix a) =
  Some (RV.Eqn (id a) w true None (RV.resize w (slice (update t) 106 o w))).
Definition verified f q :=
  let t := port_at q in
  member f (alloc t) 1 /\ member f (fresh t) 44 /\ member f (virtual t) 32 /\
  member f (tag t) 7 /\ member f (std t) 1 /\ member f (std_payload t) 47 /\
  member f (sta t) 1 /\ member f (sta_payload t) 58 /\
  member f (response t) 1 /\ member f (response_payload t) 35 /\
  route_eq f (stale t) 32 (VExprCond (ref (sta t)) (RV.lit 32 0) (ref (old q 12))) /\
  route_eq f (physical t) 32 (VExprCond (ref (response t)) (slice (response_payload t) 35 1 32)
    (ref (stale t))) /\
  route_eq f (newdata t) 32 (VExprCond (ref (std t)) (slice (std_payload t) 47 0 32)
    (ref (old q 2))) /\
  route_eq f (newfunc t) 3 (VExprCond (ref (sta t)) (slice (sta_payload t) 58 1 3)
    (ref (old q 6))) /\
  route_eq f (update t) 106 (bundle t) /\ member f (update t) 106 /\
  latch f q t 2 10 32 /\ latch f q t 12 42 32 /\ latch f q t 6 7 3.
Definition tested ns := fold_right (fun n P => verified cache (Z.of_nat n) /\ P) True ns.
Lemma all_checked : tested (seq 0 64).
Proof. vm_compute. do 64 (split;[repeat constructor|]). exact I. Qed.
Lemma compatible (f g:nat -> nat -> option RV.equation) q :
  (forall p n, f p n = g p n) -> verified f q -> verified g q.
Proof.
  intros E C. unfold verified,latch,member,route_eq in C |- *.
  repeat rewrite E in C. exact C.
Qed.
Lemma valid q : 0 <= q < 64 -> verified (row_at cells) q.
Proof.
  intro Q.
  assert (C : verified cache q).
  { assert (N : In (Z.to_nat q) (seq 0 64)) by (apply in_seq;lia).
    pose proof all_checked as K. revert N K. generalize (seq 0 64).
    induction l as [|n ns IH];[contradiction|]. intros [E|N] [P R].
    - rewrite E,Z2Nat.id in P by lia. exact P.
    - now apply IH. }
  exact (compatible _ _ _ cached C).
Qed.
End StqUpdate.
