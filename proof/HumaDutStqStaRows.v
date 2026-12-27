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
From Huma Require Import HumaDutStqDataRows HumaDutStqDataMux.
Import StqDataRows.
Module StqStaRows.
Record lane := Lane { src:source; ticket:pin; func:pin; atomic:pin }.
Definition s0 := Lane (Src (Pin 53021 296 107) (Pin 236440 849 468) (Pin 236433 849 461) (Pin 236432 849 460) (Pin 56587 8 208)) (Pin 236416 849 444) (Pin 236424 849 452) (Pin 94070 31 38).
Definition s1 := Lane (Src (Pin 53041 296 108) (Pin 236469 849 497) (Pin 236462 849 490) (Pin 236461 849 489) (Pin 56589 8 276)) (Pin 236445 849 473) (Pin 236453 849 481) (Pin 94072 32 109).
Definition s2 := Lane (Src (Pin 53061 296 109) (Pin 236498 849 526) (Pin 236491 849 519) (Pin 236490 849 518) (Pin 56591 8 344)) (Pin 236474 849 502) (Pin 236482 849 510) (Pin 94074 32 241).
Definition well s := src_ok (src s) /\ at_pin (ticket s) 7 /\ at_pin (func s) 3 /\ at_pin (atomic s) 1.
Lemma ok : well s0 /\ well s1 /\ well s2.
Proof. vm_compute. repeat constructor. Qed.
Definition expr s :=
  let a:=src s in
  join 58 43
    (join 15 8 (join 7 6 (ref (valid_id a)) (ref (slot_id a)))
      (join 8 1 (ref (rob_id a)) (ref (phase_id a))))
    (join 43 4 (join 39 7 (ref (operand_id a)) (ref (ticket s)))
      (join 4 1 (ref (func s)) (ref (atomic s)))).
Definition cache :=
  let b305 := bank 305 in
  let b308 := bank 308 in
  let b312 := bank 312 in
  let b313 := bank 313 in
  let b320 := bank 320 in
  fun p n => nth_error (
    if Z.of_nat p =? 305 then b305 else
    if Z.of_nat p =? 308 then b308 else
    if Z.of_nat p =? 312 then b312 else
    if Z.of_nat p =? 313 then b313 else
    if Z.of_nat p =? 320 then b320 else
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
Definition discover n := Stages (cell 305 (263+n)) (cell 305 (336+n)) (cell 305 (409+n))
  (cell 308 (80+n)) (if Nat.ltb n 11 then cell 312 (232+n) else cell 313 (n-11)).
Definition tab := Eval vm_compute in map discover (seq 0 64).
Definition gates q := nth (Z.to_nat q) tab (discover 0).
Definition verified f q :=
  let t := gates q in let u := port_at q in
  member f (hit0 t) 1 /\ member f (hit1 t) 1 /\ member f (hit2 t) 1 /\
  route_eq f (sta u) 1 (seen t) /\
  route_eq f (payload0 t) 58 (VExprCond (ref (hit0 t)) (expr s0) (RV.lit 58 0)) /\
  route_eq f (payload1 t) 58 (VExprCond (ref (hit1 t)) (expr s1) (ref (payload0 t))) /\
  route_eq f (sta_payload u) 58 (VExprCond (ref (hit2 t)) (expr s2) (ref (payload1 t))).
Definition tested ns := fold_right (fun n P => verified cache (Z.of_nat n) /\ P) True ns.
Lemma checked : tested (seq 0 64).
Proof. vm_compute. do 64 (split;[repeat constructor|]). exact I. Qed.
Lemma ext (f g:nat -> nat -> option RV.equation) q :
  (forall p n, f p n = g p n) -> verified f q -> verified g q.
Proof. intros E C. unfold verified,member,route_eq in *. repeat rewrite E in C. exact C. Qed.
Lemma valid q : 0 <= q < 64 -> verified (row_at cells) q.
Proof.
  intro Q. apply (ext _ _ _ cached).
  assert (N : In (Z.to_nat q) (seq 0 64)) by (apply in_seq;lia).
  pose proof checked as K. revert N K. generalize (seq 0 64).
  induction l as [|n ns IH];[contradiction|]. intros [E|N] [P R].
  - rewrite E,Z2Nat.id in P by lia. exact P.
  - now apply IH.
Qed.
End StqStaRows.
