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
Import StqDataRows StqDataMux.
Module StqDataMatch.
Record circuit := Circuit { eq_slot:pin; eq_rob:pin; eq_phase:pin; live:pin; owned:pin }.
Definition table :=
  let b8:=bank 8 in let b11:=bank 11 in let b12:=bank 12 in
  let b297:=bank 297 in let b302:=bank 302 in let b305:=bank 305 in let b306:=bank 306 in let b856:=bank 856 in let b857:=bank 857 in
  fun p n => nth_error (
    if Z.of_nat p =? 8 then b8 else if Z.of_nat p =? 11 then b11 else
    if Z.of_nat p =? 12 then b12 else if Z.of_nat p =? 297 then b297 else
    if Z.of_nat p =? 302 then b302 else if Z.of_nat p =? 856 then b856 else
    if Z.of_nat p =? 857 then b857 else if Z.of_nat p =? 305 then b305 else
    if Z.of_nat p =? 306 then b306 else bank p) n.
Lemma table_eq p n : table p n = row_at cells p n.
Proof.
  unfold table. enough (forall p, nth_error (bank p) n = row_at cells p n) as T.
  { repeat match goal with
    | |- context[if Z.of_nat p =? ?k then _ else _] =>
      destruct (Z.of_nat p =? k) eqn:?; [replace p with (Z.to_nat k) by
        (match goal with E : (Z.of_nat p =? k) = true |- _ => apply Z.eqb_eq in E;lia end);apply T|]
    end. apply T. }
  clear p. intro p. unfold bank,row_at. destruct (nth_error cells p) as [s|];[destruct (RV.decode s)|];
    try reflexivity;destruct n;reflexivity.
Qed.
Definition pick_pin p n := Pin (match table p n with Some x => RV.lhs x | None => 0 end) p n.
Definition cmp_pin n := if n <? 1294 then pick_pin 11 (Z.to_nat n) else pick_pin 12 (Z.to_nat (n-1294)).
Definition discover i q := Circuit
  (pick_pin 8 (Z.to_nat (423+i*142+q))) (cmp_pin (246+i+23*q)) (cmp_pin (252+i+23*q))
  (pick_pin 297 (Z.to_nat (404+i*136+q)))
  (pick_pin 302 (Z.to_nat ((if i =? 0 then 202 else if i =? 1 then 343 else 416)+q))).
Definition circuits := Eval vm_compute in
  map (fun i => map (fun q => discover i (Z.of_nat q)) (seq 0 64)) [0;1;2].
Definition net i q := nth (Z.to_nat q) (nth i circuits []) (discover 0 0).
Definition slot_test s q :=
  if q =? 0 then VExprUniOp VUniNot (ref (slot_id s))
  else VExprBinOp VBinEq (ref (slot_id s)) (RV.lit 6 q).
Definition verified f q s h t :=
  member f (old q 15) 7 /\ member f (old q 14) 1 /\
  route_eq f (eq_slot t) 1 (slot_test s q) /\
  route_eq f (eq_rob t) 1 (VExprBinOp VBinEq (ref (rob_id s)) (ref (old q 15))) /\
  route_eq f (eq_phase t) 1 (VExprBinOp VBinEq (ref (phase_id s)) (ref (old q 14))) /\
  route_eq f (live t) 1 (VExprBinOp VBinLAnd (ref (valid_id s)) (ref (eq_slot t))) /\
  route_eq f (owned t) 1 (VExprBinOp VBinLAnd (ref (live t)) (ref (eq_rob t))) /\
  route_eq f h 1 (VExprBinOp VBinLAnd (ref (owned t)) (ref (eq_phase t))).
Definition tested i s h ns :=
  fold_right (fun n P => let q:=Z.of_nat n in verified table q s (h (path q)) (net i q) /\ P) True ns.
Lemma ext (f g:nat -> nat -> option RV.equation) q s h t :
  (forall p n, f p n = g p n) -> verified f q s h t -> verified g q s h t.
Proof. intros E C. unfold verified,member,route_eq in *. repeat rewrite E in C. exact C. Qed.
Lemma from_list i s h q : tested i s h (seq 0 64) -> 0 <= q < 64 ->
  verified (row_at cells) q s (h (path q)) (net i q).
Proof.
  intros K Q. apply (ext _ _ _ _ _ _ table_eq).
  assert (N : In (Z.to_nat q) (seq 0 64)) by (apply in_seq;lia).
  revert N K. generalize (seq 0 64).
  induction l as [|n ns IH];[contradiction|]. intros [E|N] [P R].
  - rewrite E,Z2Nat.id in P by lia. exact P.
  - now apply IH.
Qed.
End StqDataMatch.
